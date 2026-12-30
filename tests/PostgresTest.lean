module

import Espal
meta import Espal

/-!
Tests for `espal-postgres` against a real server. `lake exe postgres-test` reads a libpq
connection string from `ESPAL_TEST_DATABASE`, and fails when the variable is missing, so a run
that tested nothing can't pass. The role must be allowed to end its own other sessions, as a
superuser or a member of `pg_signal_backend` is.

`lake test` doesn't run these, since it needs no services.
-/

open Espal Espal.Postgres Std.Async Routing

/-- The rows of a read, which fails when Postgres refuses it. -/
def Espal.Database.read (database : Database) (s : Statement) : Async Rows := do
  (← database.query s).orFail

/-- The rows of a write, which fails when Postgres refuses it. -/
def Espal.Database.write (database : Database) (s : Statement) : Async Rows := do
  (← database.statement s).orFail

/-- Fails the run with `message` unless `ok`. -/
def check (message : String) (ok : Bool) : IO Unit :=
  unless ok do
    throw (IO.userError message)

/-- The error message of `action`, or `none` when it succeeds. -/
def failure? {α : Type} (action : Async α) : IO (Option String) := do
  match ← (Async.block action).toBaseIO with
  | .ok _ =>
    return none
  | .error error =>
    return some (toString error)

/-- Whether `needle` occurs in `text`. -/
def mentions (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

/-! ## A table served from the database -/

def listItems (_ : Public) : Handler Text := do
  let rows ← query ⟨"select name from espal_test_items order by id", #[]⟩
  return ", ".intercalate (rows.toList.map fun row => ((row[0]?).getD none).getD "null")

def addItem (_ : Public) (name : String) : Handler Text := do
  let rows ← statement ⟨"insert into espal_test_items (name) values ($1) returning id", #[name]⟩
  return s!"added {rows.size}"

def sneakyDelete (_ : Public) : Handler Text := do
  let _ ← query ⟨"delete from espal_test_items", #[]⟩
  return "deleted"

@[budget 2]
def addOnce (_ : Public) (name : String) (key : IdempotencyKey) : Handler Text := do
  match ← once key [⟨"insert into espal_test_keys values ($1, 1)", #[name]⟩] with
  | .ok (.fresh _) =>
    return "added"
  | .ok .repeated =>
    return "repeated"
  | .error _ =>
    return "refused"

@[budget 1]
def bump (_ : Public) (name : String) (allowed : IfMatch) :
    Fails PreconditionFailed (Tagged Text) := do
  let rows ←
    statement
        ⟨"update espal_test_versions set version = version + 1 where name = $1 and \
          ($2 = '*' or version = any(nullif($2, '*')::bigint[])) returning version",
          #[name, allowed.param]⟩
  match (rows[0]? >>= (·[0]?)).join.bind natOfDigits? with
  | some version =>
    return ⟨⟨version⟩, "bumped"⟩
  | none =>
    throw {}

/-- The row's tag, read from its version. -/
@[budget 1]
def readVersion (_ : Public) (name : String) : Handler (Tagged Text) := do
  let rows ← query ⟨"select version from espal_test_versions where name = $1", #[name]⟩
  return ⟨⟨((rows[0]? >>= (·[0]?)).join.bind natOfDigits?).getD 0⟩, "read"⟩

/-- Creates the row at version 1 unless it exists. A statement that returns no row found it
present. -/
@[budget 1]
def createVersion (_ : Public) (name : String) (_ : IfAbsent) :
    Fails PreconditionFailed (Tagged Text) := do
  let rows ←
    statement
        ⟨"insert into espal_test_versions values ($1, 1) on conflict (name) do nothing \
          returning version",
          #[name]⟩
  match (rows[0]? >>= (·[0]?)).join.bind natOfDigits? with
  | some version =>
    return ⟨⟨version⟩, "created"⟩
  | none =>
    throw {}

api Items where
  PUT "/versions/:name" => bump
  GET "/versions/:name" => readVersion
  POST "/versions/:name" => createVersion
  POST "/once/:name" => addOnce
  GET "/items" => listItems
  POST "/items/:name" => addItem
  GET "/sneaky" => sneakyDelete

/-- The status and body of `Items`' answer to a request, served with `database`. -/
def request (database : Database) (method : Std.Http.Method) (path : List String)
    (keys : List String := []) (ifMatch : List String := []) (ifNoneMatch : List String := []) :
    IO (Option (UInt16 × String)) := do
  match Items.reply? method path [] {} .empty with
  | none =>
    return none
  | some _ =>
    match matchTable Items.routes method path with
    | some (_, guarded) =>
      match guarded.endpoint none with
      | .noBody run =>
        match
          ←
            (Async.block
                  ((run [] { idempotencyKeys := keys, ifMatch, ifNoneMatch }).run
                    database)).toBaseIO with
        | .ok reply =>
          return some (reply.status, (String.fromUTF8? reply.body).getD "")
        | .error _ =>
          return some (500, "")
      | .withBody .. | .paged .. =>
        return none
    | none =>
      return none

/-- Every check, against the pool's database. -/
def checks (pool : Pool) (server : String) : IO Unit := do
  let database := pool.database
  let run (s : Statement) : IO Rows := Async.block (database.write s)
  let read (s : Statement) : IO Rows := Async.block (database.read s)
  -- A wrong connection string fails at startup, and the error holds no password.
  match
    ←
      (Pool.connect
            (.wrap "host=127.0.0.1 port=1 password=hunter2 connect_timeout=2")).toBaseIO with
  | .ok _ =>
    throw (IO.userError "a pool connected to a port nobody listens on")
  | .error error =>
    check s!"a failed connection should not print the password, got {error}"
        !(mentions (toString error) "hunter2")
  discard <| run ⟨"drop table if exists espal_test_items", #[]⟩
  discard <| run ⟨"create table espal_test_items (id serial primary key, name text)", #[]⟩
  -- Parameters travel beside the SQL, so text that looks like SQL is stored as text.
  let tricky := ["plain", "it's", "'; drop table espal_test_items; --", "ünïcödé ✓", "", "$1"]
  for name in tricky do
    discard <| run ⟨"insert into espal_test_items (name) values ($1)", #[name]⟩
  discard <| run ⟨"insert into espal_test_items (name) values (null)", #[]⟩
  let rows ← read ⟨"select name from espal_test_items order by id", #[]⟩
  check s!"the rows should hold what was sent, got {repr rows}"
      (rows == (tricky.map fun name => #[some name]).toArray ++ #[#[none]])
  -- A statement with no rows gives none, and several columns arrive in order.
  let rows ← read ⟨"select id, name from espal_test_items where name = $1", #["it's"]⟩
  check s!"one row with two columns, got {repr rows}" (rows == #[#[some "2", some "it's"]])
  let rows ← read ⟨"select name from espal_test_items where id = $1", #["999"]⟩
  check s!"no rows, got {repr rows}" (rows == #[])
  -- The read-only sessions refuse a write, whatever the handler called it.
  let refused ← failure? (database.read ⟨"delete from espal_test_items", #[]⟩)
  check s!"a query that deletes should be refused with 25006, got {repr refused}"
      ((refused.map (mentions · "25006")).getD false)
  let refused ← failure? (database.read ⟨"insert into espal_test_items (name) values ('x')", #[]⟩)
  check s!"a query that inserts should be refused with 25006, got {repr refused}"
      ((refused.map (mentions · "25006")).getD false)
  -- A `select` that calls a function which writes is refused too.
  discard <|
      run
        ⟨"create or replace function espal_test_add() returns int language sql as $$ insert into espal_test_items (name) values ('sneaked') returning id $$",
          #[]⟩
  let refused ← failure? (database.read ⟨"select espal_test_add()", #[]⟩)
  check s!"a query that calls a writing function should be refused with 25006, got {repr refused}"
      ((refused.map (mentions · "25006")).getD false)
  discard <| run ⟨"drop function espal_test_add()", #[]⟩
  let rows ← read ⟨"select count(*) from espal_test_items", #[]⟩
  check s!"the refused writes should change nothing, got {repr rows}" (rows == #[#[some "7"]])
  -- A refused statement fails alone, and its connection keeps working.
  for _ in [0:4] do
    let refused ← failure? (database.write ⟨"select from where", #[]⟩)
    check s!"a syntax error should be refused with 42601, got {repr refused}"
        ((refused.map (mentions · "42601")).getD false)
    let rows ← run ⟨"select 1", #[]⟩
    check s!"the connection should still answer, got {repr rows}" (rows == #[#[some "1"]])
  -- One statement per call: a second statement in the text is refused, and nothing runs.
  let refused ← failure? (database.write ⟨"select 1; delete from espal_test_items", #[]⟩)
  check s!"two statements in one text should be refused, got {repr refused}" refused.isSome
  let rows ← read ⟨"select count(*) from espal_test_items", #[]⟩
  check s!"the refused text should change nothing, got {repr rows}" (rows == #[#[some "7"]])
  -- Many statements in flight at once each get their own answer.
  let tasks ←
    (List.range 400).mapM fun i =>
        IO.asTask
          (Async.block
            (if i % 2 == 0 then database.read ⟨"select $1::int, pg_sleep(0.001)", #[toString i]⟩
            else database.write ⟨"select $1::int", #[toString i]⟩))
  for (task, i) in tasks.zip (List.range 400) do
    match ← IO.wait task with
    | .ok rows =>
      check s!"statement {i} should get its own answer, got {repr rows}"
          (((rows[0]?).bind (·[0]?)) == some (some (toString i)))
    | .error error =>
      throw (IO.userError s!"statement {i} failed: {error}")
  -- When the server ends every other session, the pool replaces them. No statement sent after
  -- that fails, since each connection notices the loss while it is idle.
  discard <|
      run
        ⟨"select pg_terminate_backend(pid) from pg_stat_activity where usename = current_user and pid <> pg_backend_pid()",
          #[]⟩
  IO.sleep 500
  for i in [0:16] do
    let rows ← read ⟨"select $1::int", #[toString i]⟩
    check s!"read {i} after the sessions ended, got {repr rows}" (rows == #[#[some (toString i)]])
    let rows ← run ⟨"select $1::int", #[toString i]⟩
    check s!"write {i} after the sessions ended, got {repr rows}" (rows == #[#[some (toString i)]])
  let refused ← failure? (database.read ⟨"delete from espal_test_items", #[]⟩)
  check s!"a replaced read-only session should still refuse a write, got {repr refused}"
      ((refused.map (mentions · "25006")).getD false)
  -- A statement in flight when its session ends fails, and the pool doesn't send it again.
  let slow ← IO.asTask (Async.block (database.write ⟨"select pg_sleep(5)", #[]⟩))
  IO.sleep 300
  discard <|
      (Async.block
          (database.write
            ⟨"select pg_terminate_backend(pid) from pg_stat_activity where usename = current_user and pid <> pg_backend_pid()",
              #[]⟩)).toBaseIO
  match ← IO.wait slow with
  | .ok rows =>
    throw (IO.userError s!"a statement on an ended session answered {repr rows}")
  | .error _ =>
    pure ()
  IO.sleep 500
  let rows ← run ⟨"select 1", #[]⟩
  check s!"the pool should answer after the loss, got {repr rows}" (rows == #[#[some "1"]])
  -- Postgres cancels a statement that runs past the pool's time limit, and the session stays
  -- usable. The default limit lets a short statement through.
  let quick ← Pool.connect pool.conninfo (size := 1) (timeoutMs := 200)
  let started ← IO.monoMsNow
  let cancelled ← failure? (quick.database.read ⟨"select pg_sleep(10)", #[]⟩)
  let waited := (← IO.monoMsNow) - started
  let after ← (Async.block (quick.database.read ⟨"select 1", #[]⟩)).toBaseIO
  quick.close
  check s!"a statement past its limit should be cancelled as a timeout, got {repr cancelled}"
      ((cancelled.map (mentions · "DbError.timeout")).getD false)
  check s!"the cancel should arrive near 200 ms, and took {waited} ms" (waited < 3000)
  match after with
  | .ok rows =>
    check s!"the session should answer after a cancel, got {repr rows}" (rows == #[#[some "1"]])
  | .error error =>
    throw (IO.userError s!"the session failed after a cancel: {error}")
  let rows ← read ⟨"select 1 from pg_sleep(0.3)", #[]⟩
  check s!"the default limit should let a short statement through, got {repr rows}"
      (rows == #[#[some "1"]])
  -- A session prepares each SQL text once, however often the text runs. This pool has one
  -- read-only session, which ends up holding a statement for each text below and for the count.
  let single ← Pool.connect pool.conninfo (size := 1)
  let prepared ←
    (do
          for _ in [0:5] do
            for text in ["select 1", "select 2", "select $1::int + 1"] do
              let params := if text == "select $1::int + 1" then #["1"] else #[]
              let rows ← Async.block (single.database.read ⟨text, params⟩)
              check s!"{text} should answer one row, got {repr rows}" (rows.size == 1)
          Async.block
              (single.database.read
                ⟨"select count(*) from pg_prepared_statements where name like 'espal%'", #[]⟩) :
          IO Rows).toBaseIO
  -- A table that changes under a prepared statement costs one refused use, and no more.
  let changed ←
    (do
          discard <|
              Async.block (single.database.write ⟨"drop table if exists espal_test_plan", #[]⟩)
          discard <|
              Async.block (single.database.write ⟨"create table espal_test_plan (a int)", #[]⟩)
          discard <|
              Async.block (single.database.write ⟨"insert into espal_test_plan values (1)", #[]⟩)
          let before ← Async.block (single.database.read ⟨"select * from espal_test_plan", #[]⟩)
          discard <|
              Async.block
                (single.database.write
                  ⟨"alter table espal_test_plan add column b int default 2", #[]⟩)
          let refused ← failure? (single.database.read ⟨"select * from espal_test_plan", #[]⟩)
          let after ← Async.block (single.database.read ⟨"select * from espal_test_plan", #[]⟩)
          discard <| Async.block (single.database.write ⟨"drop table espal_test_plan", #[]⟩)
          return (before, refused, after) : IO (Rows × Option String × Rows)).toBaseIO
  single.close
  match prepared with
  | .ok rows =>
    check s!"the session should hold four prepared statements, got {repr rows}"
        (rows == #[#[some "4"]])
  | .error error =>
    throw (IO.userError s!"the prepared statement check failed: {error}")
  match changed with
  | .ok (before, refused, after) =>
    check s!"the first read should see one column, got {repr before}" (before == #[#[some "1"]])
    check s!"the read after the change should be refused with 0A000, got {repr refused}"
        ((refused.map (mentions · "0A000")).getD false)
    check s!"the next read should see both columns, got {repr after}"
        (after == #[#[some "1", some "2"]])
  | .error error =>
    throw (IO.userError s!"the changed table check failed: {error}")
  -- Past its limit a session parses a text on every use, and still answers.
  let small ← Pool.connect pool.conninfo (size := 1) (maxPrepared := 2)
  let capped ←
    (do
          for round in [0:2] do
            for i in [0:5] do
              let rows ← Async.block (small.database.read ⟨s!"select {i} + {round}", #[]⟩)
              check s!"select {i} + {round} should answer, got {repr rows}"
                  (rows == #[#[some (toString (i + round))]])
          Async.block
              (small.database.read
                ⟨"select count(*) from pg_prepared_statements where name like 'espal%'", #[]⟩) :
          IO Rows).toBaseIO
  small.close
  match capped with
  | .ok rows =>
    check s!"a session limited to two should hold two prepared statements, got {repr rows}"
        (rows == #[#[some "2"]])
  | .error error =>
    throw (IO.userError s!"the limit check failed: {error}")
  -- A served table reads and writes through the pool.
  let added ← request database .post ["items", "served"]
  check s!"POST /items/served should add a row, got {repr added}" (added == some (200, "added 1"))
  let listed ← request database .get ["items"]
  check s!"GET /items should list the rows, got {repr listed}"
      (listed == some (200, ", ".intercalate (tricky ++ ["null", "served"])))
  -- The table accepts this handler, since it calls `query`. Postgres refuses its SQL.
  let sneaky ← request database .get ["sneaky"]
  check s!"GET /sneaky should fail, got {repr sneaky}" (sneaky == some (500, ""))
  let listed ← request database .get ["items"]
  check s!"the rows should survive GET /sneaky, got {repr listed}"
      (listed == some (200, ", ".intercalate (tricky ++ ["null", "served"])))
  -- A refusal arrives as a value that names the constraint or the column.
  discard <| run ⟨"drop table if exists espal_test_orders", #[]⟩
  discard <| run ⟨"drop table if exists espal_test_keys", #[]⟩
  discard <|
      run
        ⟨"create table espal_test_keys (key text constraint espal_test_keys_once primary key, \
          uses int not null constraint espal_test_keys_some check (uses > 0))",
          #[]⟩
  discard <|
      run
        ⟨"create table espal_test_orders (key text constraint espal_test_orders_key references \
          espal_test_keys)",
          #[]⟩
  let insertKey (key uses : String) : Statement :=
    ⟨"insert into espal_test_keys values ($1, $2)", #[key, uses]⟩
  let insertOrder (key : String) : Statement :=
    ⟨"insert into espal_test_orders values ($1)", #[key]⟩
  let ask (s : Statement) : IO Answer := Async.block (database.statement s)
  let first ← ask (insertKey "a" "1")
  check s!"a new key should be accepted, got {repr first}" (first == .ok #[])
  let again ← ask (insertKey "a" "1")
  check s!"a repeated key should name its constraint, got {repr again}"
      (again == .error (.unique "espal_test_keys_once"))
  let orphan ← ask (insertOrder "missing")
  check s!"an order without a key should name the foreign key, got {repr orphan}"
      (orphan == .error (.foreignKey "espal_test_orders_key"))
  let zero ← ask (insertKey "b" "0")
  check s!"a failed check should name its constraint, got {repr zero}"
      (zero == .error (.check "espal_test_keys_some"))
  let null ← ask ⟨"insert into espal_test_keys values ('c', null)", #[]⟩
  check s!"a null should name its column, got {repr null}" (null == .error (.notNull "uses"))
  let readOnly ← Async.block (database.query (insertKey "d" "1"))
  check s!"a write on a read-only session should hold 25006, got {repr readOnly}"
      (match readOnly with
      | .error (.other "25006" _) => true
      | _ => false)
  -- A batch takes effect whole. Its statements commit together and return their rows in order.
  let batch (ss : List Statement) : IO (Except DbError (List Rows)) :=
    Async.block (database.atomically ss)
  let both ←
    batch
        [insertKey "k1" "1", insertOrder "k1",
          ⟨"select key from espal_test_orders order by key", #[]⟩]
  check s!"a batch should return the rows of each statement, got {repr both}"
      (both == .ok [#[], #[], #[#[some "k1"]]])
  -- A refusal rolls back the statements before it and skips the ones after it.
  let refused ← batch [insertKey "k2" "1", insertKey "k1" "1", insertKey "k3" "1"]
  check s!"a batch with a repeated key should be refused whole, got {repr refused}"
      (refused == .error (.unique "espal_test_keys_once"))
  let keys ← read ⟨"select key from espal_test_keys order by key", #[]⟩
  check s!"a refused batch should leave no row, got {repr keys}"
      (keys == #[#[some "a"], #[some "k1"]])
  -- A refusal at the commit rolls the batch back too, as a deferred constraint gives.
  discard <|
      run
        ⟨"alter table espal_test_orders alter constraint espal_test_orders_key deferrable \
          initially deferred",
          #[]⟩
  let late ← batch [insertKey "k4" "1", insertOrder "nobody"]
  check s!"a refusal at the commit should refuse the batch, got {repr late}"
      (late == .error (.foreignKey "espal_test_orders_key"))
  let keys ← read ⟨"select key from espal_test_keys order by key", #[]⟩
  check s!"a batch refused at its commit should leave no row, got {repr keys}"
      (keys == #[#[some "a"], #[some "k1"]])
  -- Batches from many handlers share a session with single statements, and each gets its own.
  let mixed ←
    (List.range 40).mapM fun i =>
        IO.asTask
          (do
            if i % 2 == 0 then
              let answer ←
                batch
                    [⟨"select $1::int", #[toString i]⟩,
                      if i % 4 == 0 then ⟨"select 1 / 0", #[]⟩
                      else ⟨"select $1::int + 1", #[toString i]⟩]
              return (answer.toOption.map fun rows => rows.map fun r => (r[0]?).bind (·[0]?))
            else
              let rows ← run ⟨"select $1::int", #[toString i]⟩
              return some [(rows[0]?).bind (·[0]?)])
  for (i, task) in (List.range 40).zip mixed do
    let got ← IO.ofExcept (← IO.wait task)
    let want :=
      if i % 4 == 0 then none
      else
        if i % 2 == 0 then some [some (some (toString i)), some (some (toString (i + 1)))]
        else some [some (some (toString i))]
    check s!"request {i} should get its own answer, got {repr got}" (got == want)
  let empty ← batch []
  check s!"an empty batch should give no rows, got {repr empty}" (empty == .ok [])
  -- A write under a key takes effect once, whoever retries and however the retries race.
  discard <| run ⟨"drop table if exists espal_idempotency_keys", #[]⟩
  let setup ← Async.block (database.atomically IdempotencyKey.table)
  check s!"the key table's statements should run, got {repr setup}" (setup.toOption.isSome)
  let setup ← Async.block (database.atomically IdempotencyKey.table)
  check s!"the key table's statements should run twice, got {repr setup}" (setup.toOption.isSome)
  let under (key : IdempotencyKey) (ss : List Statement) : IO (Except DbError Once) :=
    Async.block ((once key ss).run database)
  let some paid := IdempotencyKey.ofString? "orders.pay" "attempt-1"
    | throw (IO.userError "a short key should be accepted")
  let some refund := IdempotencyKey.ofString? "orders.refund" "attempt-1"
    | throw (IO.userError "a short key should be accepted")
  let pay : List Statement := [insertKey "paid" "1", ⟨"select 41 + 1", #[]⟩]
  let first ← under paid pay
  check s!"a new key should write and return its rows, got {repr first}"
      (first == .ok (.fresh [#[], #[#[some "42"]]]))
  let retry ← under paid pay
  check s!"a used key should be a repeat, got {repr retry}" (retry == .ok .repeated)
  let other ← under refund [⟨"select 1", #[]⟩]
  check s!"the same key in another scope should be new, got {repr other}"
      (other == .ok (.fresh [#[#[some "1"]]]))
  -- A unique refusal from the write itself is a refusal, and its key stays free.
  let some clash := IdempotencyKey.ofString? "orders.pay" "attempt-2"
    | throw (IO.userError "a short key should be accepted")
  let refused ← under clash [insertKey "paid" "1"]
  check s!"a clash in the write should name the write's constraint, got {repr refused}"
      (refused == .error (.unique "espal_test_keys_once"))
  let again ← under clash [insertKey "paid-2" "1"]
  check s!"a key whose write was refused should be free, got {repr again}"
      (again == .ok (.fresh [#[]]))
  -- Twenty requests race on one key. One writes, and the others see a repeat.
  let some raced := IdempotencyKey.ofString? "orders.pay" "attempt-3"
    | throw (IO.userError "a short key should be accepted")
  let racers ←
    (List.range 20).mapM fun _ =>
        IO.asTask (under raced [⟨"select pg_sleep(0.05)", #[]⟩, insertKey "raced" "1"])
  let mut fresh := 0
  let mut repeated := 0
  for task in racers do
    match ← IO.ofExcept (← IO.wait task) with
    | .ok (.fresh _) =>
      fresh := fresh + 1
    | .ok .repeated =>
      repeated := repeated + 1
    | .error error =>
      throw (IO.userError s!"a racing request was refused: {repr error}")
  check s!"one racer should write and nineteen repeat, got {fresh} and {repeated}"
      (fresh == 1 && repeated == 19)
  let rows ← read ⟨"select count(*) from espal_test_keys where key = 'raced'", #[]⟩
  check s!"the raced write should be in effect once, got {repr rows}" (rows == #[#[some "1"]])
  -- A handler that takes its key from the header writes once for two requests with one key.
  let sent ← request database .post ["once", "header"] ["attempt-4"]
  check s!"a request with a new key should write, got {repr sent}" (sent == some (200, "added"))
  let resent ← request database .post ["once", "header"] ["attempt-4"]
  check s!"a retry with the same header should be a repeat, got {repr resent}"
      (resent == some (200, "repeated"))
  let rows ← read ⟨"select count(*) from espal_test_keys where key = 'header'", #[]⟩
  check s!"the write under a header key should be in effect once, got {repr rows}"
      (rows == #[#[some "1"]])
  let stored ← read ⟨"select scope from espal_idempotency_keys where key = 'attempt-4'", #[]⟩
  check s!"the key's scope should be the row's method and path, got {repr stored}"
      (stored == #[#[some "POST /once/:name"]])
  let bare ← request database .post ["once", "bare"]
  check s!"a request without the header should get 400, got {repr (bare.map (·.1))}"
      ((bare.map (·.1)) == some 400)
  -- A request for a tenant touches that tenant's rows only, under a row-level security policy.
  discard <| run ⟨"drop table if exists espal_test_tenants", #[]⟩
  discard <| run ⟨"create table espal_test_tenants (tenant text not null, name text not null)", #[]⟩
  discard <| run ⟨"alter table espal_test_tenants enable row level security", #[]⟩
  discard <| run ⟨"alter table espal_test_tenants force row level security", #[]⟩
  discard <|
      run
        ⟨"create policy espal_test_tenants_own on espal_test_tenants \
          using (tenant = current_setting('espal.tenant', true)) \
          with check (tenant = current_setting('espal.tenant', true))",
          #[]⟩
  let some acme := Tenant.ofString? "acme"
    | throw (IO.userError "a tenant with a name should be accepted")
  let some globex := Tenant.ofString? "globex"
    | throw (IO.userError "a tenant with a name should be accepted")
  check "the empty text should name no tenant" (Tenant.ofString? "").isNone
  -- Postgres skips every policy for a superuser and for a role with `bypassrls`. Such a role
  -- runs the tenant's requests as a plain role instead.
  let exempt ←
    read ⟨"select rolsuper or rolbypassrls from pg_roles where rolname = current_user", #[]⟩
  let conninfo ←
    if exempt == #[#[some "t"]] then
      do
        discard <|
            run
              ⟨"do $$ begin if not exists (select from pg_roles where rolname = \
              'espal_test_tenant') then create role espal_test_tenant; end if; end $$",
                #[]⟩
        discard <|
            run
              ⟨"grant select, insert, update on espal_test_tenants, espal_idempotency_keys \
              to espal_test_tenant",
                #[]⟩
        pure (Secret.wrap (pool.conninfo.reveal ++ " options='-c role=espal_test_tenant'"))
    else
      pure pool.conninfo
  -- One connection of each kind, so every request below shares its session with the others.
  let shared ← Pool.connect conninfo (size := 1)
  let forAcme := shared.database (some acme)
  let forGlobex := shared.database (some globex)
  let unscoped := shared.database
  let add (tenant name : String) : Statement :=
    ⟨"insert into espal_test_tenants values ($1, $2)", #[tenant, name]⟩
  let names : Statement := ⟨"select name from espal_test_tenants order by name", #[]⟩
  let isolated ←
    (do
          let first ← Async.block (forAcme.statement (add "acme" "a1"))
          check s!"a tenant should insert its own row, got {repr first}" (first == .ok #[])
          let both ←
            Async.block (forGlobex.atomically [add "globex" "g1", add "globex" "g2", names])
          check s!"a batch for a tenant should see its own rows, got {repr both}"
              (both == .ok [#[], #[], #[#[some "g1"], #[some "g2"]]])
          let some key := IdempotencyKey.ofString? "tenants.add" "attempt-5"
            | throw (IO.userError "a short key should be accepted")
          let keyed ← Async.block ((once key [add "acme" "a2", names]).run forAcme)
          check s!"a keyed write for a tenant should see its own rows, got {repr keyed}"
              (keyed == .ok (.fresh [#[], #[#[some "a1"], #[some "a2"]]]))
          let again ← Async.block ((once key [add "acme" "a3"]).run forAcme)
          check s!"a retry for a tenant should be a repeat, got {repr again}"
              (again == .ok .repeated)
          let seen ← Async.block (forAcme.query names)
          check s!"a read for a tenant should see its own rows, got {repr seen}"
              (seen == .ok #[#[some "a1"], #[some "a2"]])
          -- Another tenant's use of the same key in the same scope is a first use.
          let theirs ← Async.block ((once key [add "globex" "g3"]).run forGlobex)
          check s!"another tenant's first use of a key should be fresh, got {repr theirs}"
              (theirs == .ok (.fresh [#[]]))
          let theirs ← Async.block ((once key [add "globex" "g4"]).run forGlobex)
          check s!"another tenant's retry should be a repeat, got {repr theirs}"
              (theirs == .ok .repeated)
          let keys : Statement :=
            ⟨"select tenant from espal_idempotency_keys where key = 'attempt-5'", #[]⟩
          let mine ← Async.block (forAcme.query keys)
          check s!"a tenant should see its own keys only, got {repr mine}"
              (mine == .ok #[#[some "acme"]])
          let none ← Async.block (unscoped.query keys)
          check s!"a request with no tenant should see no tenant's keys, got {repr none}"
              (none == .ok #[])
          let other ← Async.block (forGlobex.query names)
          check s!"the other tenant should see its own rows, got {repr other}"
              (other == .ok #[#[some "g1"], #[some "g2"], #[some "g3"]])
          -- The sessions just ran for a tenant. A request with none must not inherit it.
          let leaked ← Async.block (unscoped.query names)
          check s!"a read with no tenant should see no rows, got {repr leaked}" (leaked == .ok #[])
          let leaked ← Async.block (unscoped.statement names)
          check s!"a statement with no tenant should see no rows, got {repr leaked}"
              (leaked == .ok #[])
          let forged ← Async.block (forAcme.statement (add "globex" "forged"))
          check s!"an insert for another tenant should be refused, got {repr forged}"
              (match forged with
              | .error _ => true
              | .ok _ => false)
          let stolen ←
            Async.block
                (forAcme.statement
                  ⟨"update espal_test_tenants set name = 'stolen' where tenant = 'globex' \
                    returning name",
                    #[]⟩)
          check s!"an update of another tenant's rows should match none, got {repr stolen}"
              (stolen == .ok #[])
          let wrote ← Async.block (forAcme.query (add "acme" "a4"))
          check s!"a write on a tenant's read-only session should be refused, got {repr wrote}"
              (match wrote with
              | .error _ => true
              | .ok _ => false)
          -- Requests for two tenants interleave on one session, and each sees its own rows.
          let mixed ←
            (List.range 40).mapM fun i =>
                IO.asTask (Async.block ((if i % 2 == 0 then forAcme else forGlobex).query names))
          for (task, i) in mixed.zipIdx do
            let got ← IO.ofExcept (← IO.wait task)
            let want : Answer :=
              .ok
                (if i % 2 == 0 then #[#[some "a1"], #[some "a2"]]
                else #[#[some "g1"], #[some "g2"], #[some "g3"]])
            check s!"interleaved request {i} should see its own tenant's rows, got {repr got}"
                (got == want) :
          IO Unit).toBaseIO
  shared.close
  if let .error error := isolated then
    throw (IO.userError s!"the tenant check failed: {error}")
  let rows ← read ⟨"select count(*) from espal_test_tenants", #[]⟩
  -- The test's own session has no tenant, so a policy shows it no rows unless its role is exempt.
  let visible := if exempt == #[#[some "t"]] then "5" else "0"
  check s!"the test's own session should count {visible} rows, got {repr rows}"
      (rows == #[#[some visible]])
  discard <| run ⟨"drop table espal_test_tenants", #[]⟩
  -- `once` relies on how Postgres orders two transactions that insert one key. The second waits
  -- for the first. It is refused if the first commits, and it goes ahead if the first rolls back.
  let some waited := IdempotencyKey.ofString? "orders.pay" "attempt-6"
    | throw (IO.userError "a short key should be accepted")
  let some freed := IdempotencyKey.ofString? "orders.pay" "attempt-7"
    | throw (IO.userError "a short key should be accepted")
  let first ← Pool.connect pool.conninfo (size := 1)
  let second ← Pool.connect pool.conninfo (size := 1)
  let third ← Pool.connect pool.conninfo (size := 1)
  let on (session : Pool) (sql : String) : IO Answer :=
    Async.block (session.database.statement ⟨sql, #[]⟩)
  let send (session : Pool) (key : IdempotencyKey) : IO Answer :=
    Async.block (session.database.statement key.statement)
  -- Whether some session waits for a lock, asked until it does or forty tries pass.
  let waits : IO Bool := do
    for _ in List.range 40 do
      let rows ← read ⟨"select count(*) from pg_locks where not granted", #[]⟩
      if rows != #[#[some "0"]] then
        return true
      discard <| read ⟨"select pg_sleep(0.025)", #[]⟩
    return false
  let ordered ←
    (do
          let refusedByKey (answer : Answer) : Bool :=
            answer == .error (.unique IdempotencyKey.constraint)
          discard <| on first "begin"
          let held ← send first waited
          check s!"the first insert of a key should succeed, got {repr held}" (held == .ok #[])
          discard <| on second "begin"
          let blocked ← IO.asTask (send second waited)
          check "a second insert of an uncommitted key should wait" (← waits)
          check "a waiting insert should not have an answer yet" !(← IO.hasFinished blocked)
          discard <| on first "commit"
          let refused ← IO.ofExcept (← IO.wait blocked)
          check s!"the waiting insert should be refused after a commit, got {repr refused}"
              (refusedByKey refused)
          discard <| on second "rollback"
          discard <| on first "begin"
          let held ← send first freed
          check s!"the first insert of another key should succeed, got {repr held}"
              (held == .ok #[])
          discard <| on second "begin"
          let blocked ← IO.asTask (send second freed)
          check "a second insert of the other key should wait" (← waits)
          discard <| on first "rollback"
          let went ← IO.ofExcept (← IO.wait blocked)
          check s!"the waiting insert should succeed after a rollback, got {repr went}"
              (went == .ok #[])
          -- The second transaction still holds the key, so a third waits for it in turn.
          discard <| on third "begin"
          let late ← IO.asTask (send third freed)
          check "a third insert should wait for the new holder" (← waits)
          discard <| on second "commit"
          let refused ← IO.ofExcept (← IO.wait late)
          check s!"the third insert should be refused after the commit, got {repr refused}"
              (refusedByKey refused)
          discard <| on third "rollback"
          let again ← send third freed
          check s!"an insert of a committed key should be refused at once, got {repr again}"
              (refusedByKey again) :
          IO Unit).toBaseIO
  first.close
  second.close
  third.close
  if let .error error := ordered then
    throw (IO.userError s!"the key ordering check failed: {error}")
  let kept ←
    read
        ⟨"select key from espal_idempotency_keys where key in ('attempt-6', 'attempt-7') \
        order by key",
          #[]⟩
  check s!"each key should be committed once, got {repr kept}"
      (kept == #[#[some "attempt-6"], #[some "attempt-7"]])
  -- An update that states the version it read wins against the others that read the same one.
  discard <| run ⟨"drop table if exists espal_test_versions", #[]⟩
  discard <|
      run ⟨"create table espal_test_versions (name text primary key, version bigint not null)", #[]⟩
  discard <| run ⟨"insert into espal_test_versions values ('note', 1)", #[]⟩
  let bumpers ←
    (List.range 20).mapM fun _ =>
        IO.asTask (request database .put ["versions", "note"] (ifMatch := ["\"1\""]))
  let mut won := 0
  let mut stale := 0
  for task in bumpers do
    match ← IO.ofExcept (← IO.wait task) with
    | some (200, _) =>
      won := won + 1
    | some (412, _) =>
      stale := stale + 1
    | other =>
      throw (IO.userError s!"a racing update got {repr other}")
  check s!"one update should win and nineteen get 412, got {won} and {stale}"
      (won == 1 && stale == 19)
  let rows ← read ⟨"select version from espal_test_versions where name = 'note'", #[]⟩
  check s!"the row should be at version 2, got {repr rows}" (rows == #[#[some "2"]])
  let listed ← request database .put ["versions", "note"] (ifMatch := ["\"1\", W/\"2\", \"2\""])
  check s!"a list that holds the current version should win, got {repr listed}"
      (listed == some (200, "bumped"))
  let weak ← request database .put ["versions", "note"] (ifMatch := ["W/\"3\""])
  check s!"a weak tag should allow nothing, got {repr weak}" ((weak.map (·.1)) == some 412)
  let none' ← request database .put ["versions", "note"] (ifMatch := ["\"abc\""])
  check s!"a tag that is no version should allow nothing, got {repr none'}"
      ((none'.map (·.1)) == some 412)
  let any ← request database .put ["versions", "note"] (ifMatch := ["*"])
  check s!"`*` should allow the current version, got {repr any}" (any == some (200, "bumped"))
  let missing ← request database .put ["versions", "absent"] (ifMatch := ["*"])
  check s!"`*` on a missing row should get 412, got {repr missing}"
      ((missing.map (·.1)) == some 412)
  let bare ← request database .put ["versions", "note"]
  check s!"an update without If-Match should get 428, got {repr bare}"
      ((bare.map (·.1)) == some 428)
  let rows ← read ⟨"select version from espal_test_versions where name = 'note'", #[]⟩
  check s!"the row should be at version 4, got {repr rows}" (rows == #[#[some "4"]])
  -- A read that states the version it holds gets 304 with no body, and another version gets the row.
  let same ← request database .get ["versions", "note"] (ifNoneMatch := ["\"4\""])
  check s!"a read at the held version should get 304 with no body, got {repr same}"
      (same == some (304, ""))
  let weak ← request database .get ["versions", "note"] (ifNoneMatch := ["W/\"4\""])
  check s!"a weak tag should match on a read, got {repr weak}" (weak == some (304, ""))
  let older ← request database .get ["versions", "note"] (ifNoneMatch := ["\"3\""])
  check s!"a read at an older version should get the row, got {repr older}"
      (older == some (200, "read"))
  let plain ← request database .get ["versions", "note"]
  check s!"a read without the header should get the row, got {repr plain}"
      (plain == some (200, "read"))
  -- One of several inserts of one row wins, and the others find it present.
  let creators ←
    (List.range 20).mapM fun _ =>
        IO.asTask (request database .post ["versions", "new"] (ifNoneMatch := ["*"]))
  let mut created := 0
  let mut present := 0
  for task in creators do
    match ← IO.ofExcept (← IO.wait task) with
    | some (200, _) =>
      created := created + 1
    | some (412, _) =>
      present := present + 1
    | other =>
      throw (IO.userError s!"a racing insert got {repr other}")
  check s!"one insert should win and nineteen get 412, got {created} and {present}"
      (created == 1 && present == 19)
  let again ← request database .post ["versions", "note"] (ifNoneMatch := ["*"])
  check s!"an insert of a present row should get 412, got {repr again}"
      ((again.map (·.1)) == some 412)
  let rows ← read ⟨"select version from espal_test_versions where name = 'note'", #[]⟩
  check s!"a refused insert should leave the row at version 4, got {repr rows}"
      (rows == #[#[some "4"]])
  let bare ← request database .post ["versions", "other"]
  check s!"an insert without If-None-Match should get 428, got {repr bare}"
      ((bare.map (·.1)) == some 428)
  let tags ← request database .post ["versions", "other"] (ifNoneMatch := ["\"1\""])
  check s!"an insert that lists tags should get 400, got {repr tags}" ((tags.map (·.1)) == some 400)
  let rows ← read ⟨"select count(*) from espal_test_versions", #[]⟩
  check s!"two rows should exist, got {repr rows}" (rows == #[#[some "2"]])
  -- Postgres text can't hold a NUL byte, and a C string would end at it. So the statement is
  -- refused before it is sent, whether the byte is in a parameter or in the text.
  let nulError : DbError := .other "22021" "a statement's text or parameter holds a NUL byte"
  let nul ← Async.block (database.statement ⟨"select $1::text", #["admin\x00x"]⟩)
  check s!"a parameter with a NUL byte should be refused, got {repr nul}" (nul == .error nulError)
  let nul ← Async.block (database.query ⟨"select 'a\x00b'", #[]⟩)
  check s!"a text with a NUL byte should be refused, got {repr nul}" (nul == .error nulError)
  let nul ← Async.block (database.atomically [⟨"select 1", #[]⟩, ⟨"select $1::text", #["\x00"]⟩])
  check s!"a batch with a NUL byte should be refused, got {repr nul}" (nul == .error nulError)
  let some hidden := Tenant.ofString? "acme\x00evil"
    | throw (IO.userError "the tenant id should be read")
  let nul ← Async.block ((pool.database (tenant := hidden)).query ⟨"select 1", #[]⟩)
  check s!"a tenant with a NUL byte should be refused, got {repr nul}" (nul == .error nulError)
  -- The binding refuses the byte too, for a caller that skips the check above.
  let raw ← Raw.connect server false 0
  let sent ← (raw.send "select $1::text" "" false #["a\x00b"]).toBaseIO
  check "the binding should refuse a parameter with a NUL byte" (sent matches .error _)
  let sent ← (raw.sendBatch #["select '\x00'"] #[#[]]).toBaseIO
  check "the binding should refuse a batch text with a NUL byte" (sent matches .error _)
  raw.close
  -- A statement with too many parameters is refused alone. A statement of another request
  -- that waits on the same connections still gets its own rows.
  let slow ← (Async.block (database.statement ⟨"select pg_sleep(0.3), 'mine'", #[]⟩)).asTask
  let wide ← Async.block (database.statement ⟨"select 1", Array.replicate 65536 "x"⟩)
  check s!"65536 parameters should be refused, got {repr wide}"
      (wide == .error (.other "54000" "a statement takes at most 65535 parameters"))
  let wide ← Async.block (database.atomically [⟨"select 1", Array.replicate 65536 "x"⟩])
  check s!"65536 parameters in a batch should be refused, got {repr wide}"
      (wide == .error (.other "54000" "a statement takes at most 65535 parameters"))
  for _ in [0:8] do
    let rows ← run ⟨"select 'next'", #[]⟩
    check s!"a statement after a refused one should get its own rows, got {repr rows}"
        (rows == #[#[some "next"]])
  match ← IO.wait slow with
  | .ok (.ok rows) =>
    check s!"the waiting statement should get its own rows, got {repr rows}"
        (rows == #[#[some "", some "mine"]])
  | other =>
    throw
        (IO.userError
          s!"the waiting statement should be answered, got {repr (other.toOption.map (·.toOption))}")
  -- An empty statement answers with no rows, and the connection goes on.
  for text in ["", "  ", "-- only a comment"] do
    let empty ← Async.block (database.statement ⟨text, #[]⟩)
    check s!"the empty statement {repr text} should give no rows, got {repr empty}"
        (empty == .ok #[])
    let empty ← Async.block (database.query ⟨text, #[]⟩)
    check s!"the empty query {repr text} should give no rows, got {repr empty}" (empty == .ok #[])
  for _ in [0:8] do
    let rows ← run ⟨"select 'after empty'", #[]⟩
    check s!"a statement after an empty one should be answered, got {repr rows}"
        (rows == #[#[some "after empty"]])
  -- A COPY has results this client doesn't read. Its connection closes with a message, and the
  -- pool replaces it, so later statements are answered.
  let copied ← failure? (database.statement ⟨"copy (select 1) to stdout", #[]⟩)
  check s!"a COPY should fail with a message, got {repr copied}"
      (copied.any fun message => mentions message "doesn't read")
  for _ in [0:8] do
    let rows ← run ⟨"select 'after copy'", #[]⟩
    check s!"a statement after a COPY should be answered, got {repr rows}"
        (rows == #[#[some "after copy"]])
  discard <| run ⟨"drop table espal_test_versions", #[]⟩
  discard <| run ⟨"drop table espal_idempotency_keys", #[]⟩
  discard <| run ⟨"drop table espal_test_orders", #[]⟩
  discard <| run ⟨"drop table espal_test_keys", #[]⟩
  discard <| run ⟨"drop table espal_test_items", #[]⟩

/-! ## Prepared queries against the evaluator -/

namespace Prepared

open LeanLinq

abbrev People : Schema :=
  [("Id", .int), ("Name", .string), ("Org", .long), ("Active", .bool), ("Age", .null .int),
    ("Joined", .dateTime), ("Ref", .guid)]

abbrev Db : Ctx :=
  { tables := [("espal_test_people", People)],
    params :=
      [("org", .long), ("name", .string), ("since", .dateTime), ("ref", .guid), ("min", .int)] }

def people : Table "espal_test_people" People :=
  ⟨⟩

/-- One row of `People`. -/
def person (id : Int) (name : String) (org : Int) (active : Bool) (age : Option Int)
    (joined ref : String) : Values People :=
  .cons id (.cons name (.cons org (.cons active (.cons age (.cons joined (.cons ref .nil))))))

/-- The rows in the table. One name looks like SQL, one holds text outside ASCII, and one org is
past 32 bits. -/
def rows : List (Values People) :=
  [person 1 "Ada" 7 true (some 36) "2026-01-05 09:00:00" "00000000-0000-0000-0000-000000000001",
    person 2 "Bo" 7 false none "2026-02-01 00:00:00" "00000000-0000-0000-0000-000000000002",
    person 3 "it's" 9000000000 true (some 18) "2025-12-31 23:59:59"
      "00000000-0000-0000-0000-000000000003",
    person 4 "'; drop table espal_test_people; --" 7 true (some 19) "2026-03-01 12:30:00"
      "00000000-0000-0000-0000-000000000004",
    person 5 "ünïcödé ✓" 8 true (some 70) "2026-01-05 09:00:01"
      "00000000-0000-0000-0000-000000000005"]

/-- The values of the five parameters. -/
def env (org : Int) (name since ref : String) (min : Int) : ParamEnv Db.params :=
  .cons org (.cons name (.cons since (.cons ref (.cons min .nil))))

def byOrg :=
  query! Db{
    from p in people
    where p["Org"] ==. SqlExpr.param "org"
    orderBy p["Id"].asc
    select ![p["Id"].as "Id", p["Name"].as "Name", p["Age"].as "Age"]}

def byName :=
  query! Db{
    from p in people
    where p["Name"] ==. SqlExpr.param "name"
    select ![p["Id"].as "Id", p["Org"].as "Org"]}

def since :=
  query! Db{
    from p in people
    where p["Joined"] >. SqlExpr.param "since"
    where p["Active"] ==. true
    orderBy p["Id"].asc
    select ![p["Id"].as "Id", p["Joined"].as "Joined", p["Active"].as "Active"]}

def byRef :=
  query! Db{
    from p in people
    where p["Ref"] ==. SqlExpr.param "ref"
    select ![p["Name"].as "Name", p["Ref"].as "Ref"]}

def adults :=
  query! Db{
    from p in people
    where p["Age"] >=. SqlExpr.param "min"
    where p["Age"] <. 70
    -- By a number, since a server orders text by its collation and the evaluator by code point.
    orderBy p["Age"].desc
    select ![p["Name"].as "Name", p["Age"].as "Age"]}

def page :=
  Query.from' (ts := Db) people |>.orderBy (fun p => [p["Id"].asc]) |>.limit 2 |>.offset 1

/-- Fails unless Postgres and lean-linq's evaluator give the same rows for `q`. -/
def agreeIn {c : Ctx} {s : Schema} (database : Database) (tables : TableEnv c.tables)
    (name : String) (q : Query c s) (values : ParamEnv c.params) : IO Unit := do
  let prepared ←
    match Query.prepare? q with
    | .ok prepared =>
      pure prepared
    | .error error =>
      throw (IO.userError s!"{name} should prepare, got {repr error}")
  let expected ←
    match q.run tables values with
    | .ok expected =>
      pure expected
    | .error _ =>
      throw (IO.userError s!"the evaluator should run {name}")
  match ← Async.block ((prepared.run values).run database) with
  | .ok found =>
    check s!"{name} should give the evaluator's rows {repr expected}, got {repr found}"
        (found == expected)
    check s!"{name} should give some row, or it compares nothing" !expected.isEmpty
  | .error error =>
    throw (IO.userError s!"{name} should run, got {repr error}")

/-- `agreeIn` for the people table. -/
def agree {s : Schema} (database : Database) (name : String) (q : Query Db s)
    (values : ParamEnv Db.params) : IO Unit :=
  agreeIn database (.cons rows .nil) name q values

abbrev Scores : Schema :=
  [("Id", .int), ("Price", .decimal), ("Score", .double), ("Active", .bool)]

abbrev ScoreDb : Ctx :=
  { tables := [("espal_test_scores", Scores)],
    params := [("price", .decimal), ("score", .double), ("active", .bool)] }

def scores : Table "espal_test_scores" Scores :=
  ⟨⟩

/-- The rows of the scores table. A decimal counts thousandths. -/
def scoreRows : List (Values Scores) :=
  [.cons 1 (.cons 1500 (.cons 0.5 (.cons true .nil))),
    .cons 2 (.cons (-250) (.cons 2.25 (.cons false .nil))),
    .cons 3 (.cons 1234567 (.cons (-8.0) (.cons true .nil)))]

def byPrice :=
  query! ScoreDb{
    from r in scores
    where r["Price"] >. SqlExpr.param "price"
    orderBy r["Id"].asc
    select ![r["Id"].as "Id", r["Price"].as "Price"]}

def byScore :=
  query! ScoreDb{
    from r in scores
    where r["Score"] <. SqlExpr.param "score"
    where r["Score"] >. SqlExpr.dbl (-100.5)
    orderBy r["Id"].asc
    select ![r["Id"].as "Id", r["Score"].as "Score"]}

def byActive :=
  query! ScoreDb{
    from r in scores
    where r["Active"] ==. SqlExpr.param "active"
    where r["Price"] <. SqlExpr.dec "2000.5"
    orderBy r["Id"].asc
    select ![r["Id"].as "Id", r["Active"].as "Active"]}

def checks (database : Database) : IO Unit := do
  let run (s : Statement) : IO Rows := Async.block (database.write s)
  discard <| run ⟨"drop table if exists espal_test_people", #[]⟩
  discard <|
      run
        ⟨"create table espal_test_people (\"Id\" int4 primary key, \"Name\" text not null, \"Org\" int8 not null, \"Active\" bool not null, \"Age\" int4, \"Joined\" timestamp not null, \"Ref\" uuid not null)",
          #[]⟩
  let insert := "insert into espal_test_people values ($1, $2, $3, $4, $5, $6, $7)"
  discard <|
      run
        ⟨insert,
          #["1", "Ada", "7", "t", "36", "2026-01-05 09:00:00",
            "00000000-0000-0000-0000-000000000001"]⟩
  discard <|
      run
        ⟨"insert into espal_test_people values ($1, $2, $3, $4, null, $5, $6)",
          #["2", "Bo", "7", "f", "2026-02-01 00:00:00", "00000000-0000-0000-0000-000000000002"]⟩
  discard <|
      run
        ⟨insert,
          #["3", "it's", "9000000000", "t", "18", "2025-12-31 23:59:59",
            "00000000-0000-0000-0000-000000000003"]⟩
  discard <|
      run
        ⟨insert,
          #["4", "'; drop table espal_test_people; --", "7", "t", "19", "2026-03-01 12:30:00",
            "00000000-0000-0000-0000-000000000004"]⟩
  discard <|
      run
        ⟨insert,
          #["5", "ünïcödé ✓", "8", "t", "70", "2026-01-05 09:00:01",
            "00000000-0000-0000-0000-000000000005"]⟩
  let none := "00000000-0000-0000-0000-000000000000"
  let start := "2000-01-01 00:00:00"
  agree database "a long parameter" byOrg (env 7 "" start none 0)
  agree database "a long parameter past 32 bits" byOrg (env 9000000000 "" start none 0)
  agree database "a text parameter" byName (env 0 "Ada" start none 0)
  agree database "a text parameter with a quote" byName (env 0 "it's" start none 0)
  agree database "a text parameter that looks like SQL" byName
      (env 0 "'; drop table espal_test_people; --" start none 0)
  agree database "a text parameter outside ASCII" byName (env 0 "ünïcödé ✓" start none 0)
  agree database "a timestamp parameter and a bool literal" since
      (env 0 "" "2026-01-05 09:00:00" none 0)
  agree database "a uuid parameter" byRef (env 0 "" start "00000000-0000-0000-0000-000000000003" 0)
  agree database "an int parameter on a nullable column and an int literal" adults
      (env 0 "" start none 19)
  agree database "a limit and an offset" page (env 0 "" start none 0)
  discard <| run ⟨"drop table if exists espal_test_scores", #[]⟩
  discard <|
      run
        ⟨"create table espal_test_scores (\"Id\" int4 primary key, \"Price\" numeric(12,3) not null, \"Score\" float8 not null, \"Active\" bool not null)",
          #[]⟩
  for row in
    [#["1", "1.500", "0.5", "t"], #["2", "-0.250", "2.25", "f"], #["3", "1234.567", "-8", "t"]] do
    discard <| run ⟨"insert into espal_test_scores values ($1, $2, $3, $4)", row⟩
  let scoreTables : TableEnv ScoreDb.tables := .cons scoreRows .nil
  agreeIn database scoreTables "a decimal parameter" byPrice (.cons 0 (.cons 0.0 (.cons true .nil)))
  agreeIn database scoreTables "a negative decimal parameter" byPrice
      (.cons (-1000) (.cons 0.0 (.cons true .nil)))
  agreeIn database scoreTables "a double parameter and a double literal" byScore
      (.cons 0 (.cons 2.5 (.cons true .nil)))
  agreeIn database scoreTables "a bool parameter and a decimal literal" byActive
      (.cons 0 (.cons 0.0 (.cons true .nil)))
  agreeIn database scoreTables "a false bool parameter" byActive
      (.cons 0 (.cons 0.0 (.cons false .nil)))
  discard <| run ⟨"drop table espal_test_scores", #[]⟩
  discard <| run ⟨"drop table espal_test_people", #[]⟩

end Prepared

public def main : IO UInt32 := do
  let some conninfo ←
    IO.getEnv
        "ESPAL_TEST_DATABASE" | throw (IO.userError "set ESPAL_TEST_DATABASE to a libpq connection string")
  let pool ← Pool.connect (.wrap conninfo) (size := 2)
  let outcome ←
    (do
          checks pool conninfo;
          Prepared.checks pool.database).toBaseIO
  -- The pool is closed on a failure too, since its tasks would keep the process alive.
  pool.close
  -- A closed pool connects no more, so a request that outlives it starts no new task.
  let late ← (Async.block (pool.database.query ⟨"select 1", #[]⟩)).toBaseIO
  let closed :=
    match late with
    | .error error => mentions (toString error) "the pool is closed"
    | .ok _ => false
  unless closed do
    IO.eprintln "postgres-test failed: a statement after Pool.close should fail"
    -- The session that the statement opened has a task that would keep the process alive.
    IO.Process.exit 1
  match outcome with
  | .ok () =>
    IO.println "postgres-test: every check passed"
    return 0
  | .error error =>
    IO.eprintln s!"postgres-test failed: {error}"
    return 1
