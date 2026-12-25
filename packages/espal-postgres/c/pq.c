// libpq in pipeline mode. One Lean task per connection blocks in espal_pq_next and returns the
// result of each statement in the order they were sent. Request handlers call espal_pq_send.
//
// libpq allows one thread at a time on a PGconn, so a mutex guards every libpq call. The reader
// waits in poll() without the mutex, on the socket and on an eventfd. A reply wakes it through the
// socket. A close writes to the eventfd to wake it, and so does a sender that took input off the
// socket itself. The reader also waits on the socket while no statement is in flight, so it
// notices a connection that the server closed before a handler tries to use it.
#include <lean/lean.h>
#include <libpq-fe.h>
#include <poll.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <unistd.h>

typedef struct {
  PGconn *conn;
  pthread_mutex_t mu;
  int wake;
  int inflight;
  int closed;
} pq_t;

static void pq_finalize(void *p) {
  pq_t *pq = (pq_t *)p;
  if (pq->conn) PQfinish(pq->conn);
  close(pq->wake);
  pthread_mutex_destroy(&pq->mu);
  free(pq);
}

static void pq_foreach(void *p, b_lean_obj_arg f) {
  (void)p;
  (void)f;
}

static lean_external_class *pq_class = NULL;
static pthread_once_t pq_class_once = PTHREAD_ONCE_INIT;

static void pq_register(void) { pq_class = lean_register_external_class(pq_finalize, pq_foreach); }

static lean_obj_res io_error(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static pq_t *pq_of(b_lean_obj_arg obj) { return (pq_t *)lean_get_external_data(obj); }

// Wakes the reader from its wait.
static void pq_wake(pq_t *pq) {
  uint64_t one = 1;
  ssize_t ignored = write(pq->wake, &one, sizeof one);
  (void)ignored;
}

// Runs one setting on a new connection. Returns whether the server accepted it.
static int pq_set(PGconn *conn, const char *sql) {
  PGresult *r = PQexec(conn, sql);
  int ok = PQresultStatus(r) == PGRES_COMMAND_OK;
  PQclear(r);
  return ok;
}

// Connects, optionally makes the session read-only, sets the time limit for each statement in
// milliseconds unless it is zero, and enters pipeline mode.
LEAN_EXPORT lean_obj_res espal_pq_connect(b_lean_obj_arg conninfo, uint8_t read_only,
                                          uint32_t timeout_ms) {
  pthread_once(&pq_class_once, pq_register);
  PGconn *conn = PQconnectdb(lean_string_cstr(conninfo));
  if (PQstatus(conn) != CONNECTION_OK) {
    lean_obj_res e = io_error(PQerrorMessage(conn));
    PQfinish(conn);
    return e;
  }
  char limit[64];
  snprintf(limit, sizeof limit, "SET statement_timeout = %u", (unsigned)timeout_ms);
  if ((read_only && !pq_set(conn, "SET default_transaction_read_only = on")) ||
      (timeout_ms > 0 && !pq_set(conn, limit))) {
    lean_obj_res e = io_error(PQerrorMessage(conn));
    PQfinish(conn);
    return e;
  }
  if (!PQenterPipelineMode(conn) || PQsetnonblocking(conn, 1) != 0) {
    lean_obj_res e = io_error(PQerrorMessage(conn));
    PQfinish(conn);
    return e;
  }
  pq_t *pq = (pq_t *)malloc(sizeof(pq_t));
  if (pq == NULL) {
    PQfinish(conn);
    return io_error("out of memory");
  }
  pq->wake = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
  if (pq->wake < 0) {
    free(pq);
    PQfinish(conn);
    return io_error("no file descriptor is left for the connection");
  }
  pq->conn = conn;
  pq->inflight = 0;
  pq->closed = 0;
  pthread_mutex_init(&pq->mu, NULL);
  return lean_io_result_mk_ok(lean_alloc_external(pq_class, pq));
}

// Ends a send: counts the sync that was queued, flushes, and wakes the reader when it must. The
// caller holds the mutex, and this releases it. `ok` says whether every libpq call so far worked.
static lean_obj_res pq_flush(pq_t *pq, int ok) {
  if (!ok) {
    lean_obj_res e = io_error(PQerrorMessage(pq->conn));
    pthread_mutex_unlock(&pq->mu);
    return e;
  }
  pq->inflight++;
  int f, took_input = 0;
  while ((f = PQflush(pq->conn)) == 1) {
    // The server may wait for us to read before it reads more, so take input while flushing.
    struct pollfd p = {PQsocket(pq->conn), POLLIN | POLLOUT, 0};
    if (poll(&p, 1, -1) < 0) continue;
    if (p.revents & POLLIN) {
      took_input = 1;
      if (!PQconsumeInput(pq->conn)) {
        f = -1;
        break;
      }
    }
  }
  lean_obj_res result =
      f < 0 ? io_error(PQerrorMessage(pq->conn)) : lean_io_result_mk_ok(lean_box(0));
  // The reader waits on the socket, so a reply wakes it. Input taken here no longer makes the
  // socket readable, and a failure has no reply, so those two cases wake it by hand.
  if (took_input || f < 0) pq_wake(pq);
  pthread_mutex_unlock(&pq->mu);
  return result;
}


// Whether a Lean string holds a NUL byte. libpq reads a C string, which would end at it, so the
// server would get a shorter text than the one Lean checked.
static int has_nul(b_lean_obj_arg s) {
  return strlen(lean_string_cstr(s)) != lean_string_size(s) - 1;
}

static const char *const nul_message = "a statement's text or parameter holds a NUL byte";

// Sends one statement with text parameters, followed by a sync, and flushes it. With an empty
// `name` the server parses the text for this one use. With a name it runs the prepared statement
// of that name, and `prepare` says to prepare it from the text first, in the same batch.
LEAN_EXPORT lean_obj_res espal_pq_send(b_lean_obj_arg obj, b_lean_obj_arg sql, b_lean_obj_arg name,
                                       uint8_t prepare, b_lean_obj_arg params) {
  pq_t *pq = pq_of(obj);
  const char *text = lean_string_cstr(sql);
  const char *stmt = lean_string_cstr(name);
  size_t n = lean_array_size(params);
  if (n > 65535) return io_error("a statement takes at most 65535 parameters");
  if (has_nul(sql) || has_nul(name)) return io_error(nul_message);
  for (size_t i = 0; i < n; i++)
    if (has_nul(lean_array_get_core(params, i))) return io_error(nul_message);
  const char **values = NULL;
  if (n > 0) {
    values = (const char **)malloc(n * sizeof(char *));
    if (values == NULL) return io_error("out of memory");
    for (size_t i = 0; i < n; i++) values[i] = lean_string_cstr(lean_array_get_core(params, i));
  }
  pthread_mutex_lock(&pq->mu);
  if (pq->closed) {
    pthread_mutex_unlock(&pq->mu);
    free(values);
    return io_error("the connection is closed");
  }
  int ok;
  if (stmt[0] == '\0') {
    ok = PQsendQueryParams(pq->conn, text, (int)n, NULL, values, NULL, NULL, 0);
  } else {
    ok = (!prepare || PQsendPrepare(pq->conn, stmt, text, 0, NULL)) &&
         PQsendQueryPrepared(pq->conn, stmt, (int)n, values, NULL, NULL, 0);
  }
  ok = ok && PQpipelineSync(pq->conn);
  free(values);
  return pq_flush(pq, ok);
}

// Sends several statements with text parameters and one sync after the last, and flushes them.
// The server runs statements up to a sync in one transaction, so they take effect together or
// not at all. Each text is parsed for this one use.
LEAN_EXPORT lean_obj_res espal_pq_send_batch(b_lean_obj_arg obj, b_lean_obj_arg sqls,
                                             b_lean_obj_arg paramss) {
  pq_t *pq = pq_of(obj);
  size_t count = lean_array_size(sqls);
  if (count == 0 || lean_array_size(paramss) != count)
    return io_error("a batch needs a statement, and parameters for each");
  size_t most = 0;
  for (size_t i = 0; i < count; i++) {
    b_lean_obj_arg params = lean_array_get_core(paramss, i);
    size_t n = lean_array_size(params);
    if (n > 65535) return io_error("a statement takes at most 65535 parameters");
    if (has_nul(lean_array_get_core(sqls, i))) return io_error(nul_message);
    for (size_t j = 0; j < n; j++)
      if (has_nul(lean_array_get_core(params, j))) return io_error(nul_message);
    if (n > most) most = n;
  }
  const char **values = NULL;
  if (most > 0) {
    values = (const char **)malloc(most * sizeof(char *));
    if (values == NULL) return io_error("out of memory");
  }
  pthread_mutex_lock(&pq->mu);
  if (pq->closed) {
    pthread_mutex_unlock(&pq->mu);
    free(values);
    return io_error("the connection is closed");
  }
  int ok = 1;
  for (size_t i = 0; ok && i < count; i++) {
    b_lean_obj_arg params = lean_array_get_core(paramss, i);
    size_t n = lean_array_size(params);
    for (size_t j = 0; j < n; j++) values[j] = lean_string_cstr(lean_array_get_core(params, j));
    ok = PQsendQueryParams(pq->conn, lean_string_cstr(lean_array_get_core(sqls, i)), (int)n, NULL,
                           values, NULL, NULL, 0);
  }
  ok = ok && PQpipelineSync(pq->conn);
  free(values);
  return pq_flush(pq, ok);
}

// The rows of a result as `Array (Array (Option String))`.
static lean_obj_res rows_of(const PGresult *r) {
  int rows = PQntuples(r), cols = PQnfields(r);
  lean_object *out = lean_mk_empty_array_with_capacity(lean_box(rows));
  for (int i = 0; i < rows; i++) {
    lean_object *row = lean_mk_empty_array_with_capacity(lean_box(cols));
    for (int j = 0; j < cols; j++) {
      lean_object *cell;
      if (PQgetisnull(r, i, j)) {
        cell = lean_box(0);
      } else {
        cell = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(cell, 0, lean_mk_string_from_bytes(PQgetvalue(r, i, j), PQgetlength(r, i, j)));
      }
      row = lean_array_push(row, cell);
    }
    out = lean_array_push(out, row);
  }
  return out;
}

// `Except.error (sqlstate, message, detail, first)` for a statement the server refused. `detail`
// is the constraint the server named, or else the column, or the empty string. `first` says that
// no step of the statement succeeded before the refusal, so a prepare sent with it failed.
static lean_obj_res refused_of(const PGresult *r, int first) {
  const char *state = PQresultErrorField(r, PG_DIAG_SQLSTATE);
  const char *message = PQresultErrorField(r, PG_DIAG_MESSAGE_PRIMARY);
  const char *detail = PQresultErrorField(r, PG_DIAG_CONSTRAINT_NAME);
  if (detail == NULL) detail = PQresultErrorField(r, PG_DIAG_COLUMN_NAME);
  lean_object *last = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(last, 0, lean_mk_string(detail ? detail : ""));
  lean_ctor_set(last, 1, lean_box(first ? 1 : 0));
  lean_object *tail = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(tail, 0, lean_mk_string(message ? message : PQresultErrorMessage(r)));
  lean_ctor_set(tail, 1, last);
  lean_object *triple = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(triple, 0, lean_mk_string(state ? state : ""));
  lean_ctor_set(triple, 1, tail);
  lean_object *error = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(error, 0, triple);
  return error;
}

// Blocks until the results up to the next sync are complete, and returns them as
// `Except (String × String × String × Bool) (Array Rows)`. A statement sent with a prepare has
// two results, and a batch has one for each statement. The answer is the first refusal if there
// is one, and every result in order otherwise. A lost connection is an IO error.
LEAN_EXPORT lean_obj_res espal_pq_next(b_lean_obj_arg obj) {
  pq_t *pq = pq_of(obj);
  lean_object *answer = NULL;
  int succeeded = 0, refused = 0;
  pthread_mutex_lock(&pq->mu);
  for (;;) {
    if (pq->closed) {
      pthread_mutex_unlock(&pq->mu);
      if (answer) lean_dec(answer);
      return io_error("the connection is closed");
    }
    if (!PQconsumeInput(pq->conn)) {
      lean_obj_res e = io_error(PQerrorMessage(pq->conn));
      pthread_mutex_unlock(&pq->mu);
      if (answer) lean_dec(answer);
      return e;
    }
    int ends = 0;
    while (pq->inflight > 0 && !PQisBusy(pq->conn)) {
      PGresult *r = PQgetResult(pq->conn);
      if (r == NULL) {
        // One NULL ends a statement's results, and the sync's own result follows. A second
        // NULL in a row means nothing more has arrived yet.
        if (++ends >= 2) break;
        continue;
      }
      ends = 0;
      ExecStatusType st = PQresultStatus(r);
      if (st == PGRES_PIPELINE_SYNC) {
        PQclear(r);
        pq->inflight--;
        pthread_mutex_unlock(&pq->mu);
        if (answer == NULL) return io_error("the server sent no result for a statement");
        return lean_io_result_mk_ok(answer);
      }
      // An empty statement, such as a lone comment, answers with no rows.
      if (st == PGRES_TUPLES_OK || st == PGRES_COMMAND_OK || st == PGRES_EMPTY_QUERY) {
        if (!refused) {
          if (answer == NULL) {
            answer = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(answer, 0, lean_mk_empty_array());
          }
          lean_ctor_set(answer, 0, lean_array_push(lean_ctor_get(answer, 0), rows_of(r)));
          succeeded++;
        }
      } else if (st == PGRES_PIPELINE_ABORTED) {
        // A step after a refused one before the same sync. The refusal is the answer.
      } else if (st == PGRES_FATAL_ERROR && PQstatus(pq->conn) == CONNECTION_OK) {
        if (!refused) {
          if (answer) lean_dec(answer);
          answer = refused_of(r, succeeded == 0);
          refused = 1;
        }
      } else {
        // A lost connection, or a result this client doesn't read, such as the start of a COPY.
        // The results that follow can't be matched to statements, so the caller closes.
        const char *message = PQresultErrorMessage(r);
        lean_obj_res e = io_error(message && message[0] ? message
                                      : "the server sent a result this client doesn't read");
        PQclear(r);
        pthread_mutex_unlock(&pq->mu);
        if (answer) lean_dec(answer);
        return e;
      }
      PQclear(r);
    }
    struct pollfd fds[2] = {{PQsocket(pq->conn), POLLIN, 0}, {pq->wake, POLLIN, 0}};
    pthread_mutex_unlock(&pq->mu);
    poll(fds, 2, -1);
    if (fds[1].revents & POLLIN) {
      uint64_t count;
      ssize_t ignored = read(pq->wake, &count, sizeof count);
      (void)ignored;
    }
    pthread_mutex_lock(&pq->mu);
  }
}

// Marks the connection closed and wakes its reader. The finalizer frees the connection.
LEAN_EXPORT lean_obj_res espal_pq_close(b_lean_obj_arg obj) {
  pq_t *pq = pq_of(obj);
  pthread_mutex_lock(&pq->mu);
  pq->closed = 1;
  pq_wake(pq);
  pthread_mutex_unlock(&pq->mu);
  return lean_io_result_mk_ok(lean_box(0));
}
