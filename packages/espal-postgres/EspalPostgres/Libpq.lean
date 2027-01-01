/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Effect

/-!
# The libpq binding

Five C functions in `c/pq.c` drive one libpq connection in pipeline mode. `send` writes a
statement without waiting for its result, and `next` blocks until the next result is complete.
Results come back in the order the statements were sent. `sendBatch` writes several statements
that the server runs in one transaction. `send` can prepare a statement under a
name and run it by that name later, so the server parses and plans its text once.

Lean never checks this code. `lake exe postgres-test` runs it against a real server.

A parameter travels as text beside the SQL, never inside it, and libpq's extended protocol takes
one statement per call. `send` and `sendBatch` refuse a parameter or SQL text that holds a NUL
byte. A C string ends at that byte, so the server would otherwise get a shorter text than the one
Lean checked.
-/

public section

namespace Espal.Postgres

/-- The type behind `Raw`, which only the C code can build. -/
opaque RawPointed : NonemptyType

/-- A libpq connection in pipeline mode. -/
def Raw : Type :=
  RawPointed.type

instance : Nonempty Raw :=
  RawPointed.property

/-- A statement that the server refused. -/
structure Refusal where
  /-- The five-character SQLSTATE code, such as `25006` for a write in a read-only transaction. -/
  state : String
  /-- The server's primary message. -/
  message : String
  /-- The constraint the server named, or else the column, or the empty string. -/
  detail : String
  /-- Whether nothing sent before the same sync had succeeded. -/
  first : Bool
  deriving Repr, BEq, DecidableEq

/-- The error a handler sees for a refusal. -/
def Refusal.toError (refusal : Refusal) : DbError :=
  .ofState refusal.state refusal.detail refusal.message

/-- Connects with `conninfo`. A read-only session refuses every statement that writes. The server
cancels a statement that runs longer than `timeoutMs` milliseconds, unless that is zero. -/
@[extern "espal_pq_connect"]
opaque Raw.connect (conninfo : @& String) (readOnly : Bool) (timeoutMs : UInt32) : IO Raw

/-- Sends one statement and returns without its result. With an empty `name` the server parses
`sql` for this one use. With a name it runs the prepared statement of that name, and `prepare`
says to prepare it from `sql` first, in the same batch. -/
@[extern "espal_pq_send"]
opaque Raw.send (raw : @& Raw) (sql name : @& String) (prepare : Bool) (params : @& Array String) :
    IO Unit

/-- Sends several statements and returns without their results. The server runs them in one
transaction, which commits after the last. When it refuses one, it rolls back the earlier ones and
skips the later ones. `params` holds the parameters of each statement, and the batch can't be
empty. -/
@[extern "espal_pq_send_batch"]
opaque Raw.sendBatch (raw : @& Raw) (sqls : @& Array String) (params : @& Array (Array String)) :
    IO Unit

/-- Waits for the answer to the next `send` or `sendBatch`, in the order they were sent. The
answer holds the rows of each step: two for a statement sent with a prepare, and one for each
statement of a batch. A refusal holds the SQLSTATE code, the message, the constraint or column
the server named, and whether no step had succeeded before it. It fails when the connection is
lost or closed. -/
@[extern "espal_pq_next"]
opaque Raw.next (raw : @& Raw) : IO (Except (String × String × String × Bool) (Array Rows))

/-- Closes the connection to new statements and wakes a task that waits in `next`. -/
@[extern "espal_pq_close"]
opaque Raw.close (raw : @& Raw) : IO Unit

end Espal.Postgres
