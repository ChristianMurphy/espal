/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.EffectRun
public import EspalCore.Secret
public import EspalCore.Tenant
public import EspalPostgres.Connection

/-!
# The connection pool

A `Pool` holds two sets of connections. A `query` goes to a read-only session, where Postgres
refuses a statement that writes with SQLSTATE `25006`. A `statement` goes to an ordinary session.
So the claim that a `GET` handler only reads holds for the SQL text too, enforced by the server.

Each statement takes the next connection in turn. A connection that was lost is replaced by the
next handler that reaches its slot, and handlers that reach the slot meanwhile wait for the new
connection. The statements that were on the lost connection fail, and the pool doesn't send them
again, since a write may already have run.

Each session prepares a SQL text on its first use, so Postgres parses and plans it once. When a
table changes under a prepared statement that returns its columns, Postgres refuses the next use
with SQLSTATE `0A000`. The session then forgets that text, and the use after that prepares it
again.

Postgres cancels a statement that runs past the pool's time limit. The limit is the server's, so
it doesn't cover a network that stops answering. libpq's keepalive settings in the connection
string cover that.

Each statement commits on its own. `atomically` sends its statements before one sync, and
Postgres runs the statements up to a sync in one transaction. So they commit together, or a
refusal rolls back the earlier ones and skips the later ones. Other handlers keep using the
session meanwhile, since their statements end with a sync of their own.

A handler can't read a row inside such a transaction and then choose its next statement. That
needs a session of its own for the length of the transaction, which the pool doesn't lease yet.

`Pool.database` takes an optional `Tenant`. With one, every `query`, `statement` and `atomically`
runs in a transaction that begins with `Tenant.statement`, so a row-level security policy sees
that tenant. The setting ends with the transaction, since other requests share the session. A
single statement for a tenant travels with the setting before one sync, and that path parses
the SQL text on each use.
-/

public section

namespace Espal.Postgres

open Std.Async

/-- One place in the pool, which holds a connection once a handler has needed it. -/
abbrev Slot :=
  Std.Mutex (Option Connection)

/-- Connections to one Postgres server, for reads and for writes. -/
structure Pool where
  /-- How to connect, as a libpq connection string. It may hold a password. -/
  conninfo : Secret String
  /-- The read-only sessions that `query` uses. -/
  readers : Array Slot
  /-- The sessions that `statement` uses. -/
  writers : Array Slot
  /-- Counts statements, to take connections in turn. -/
  turn : IO.Ref Nat
  /-- The most milliseconds one statement may run before Postgres cancels it. Zero sets no limit. -/
  timeoutMs : UInt32
  /-- The most SQL texts each session prepares. -/
  maxPrepared : Nat
  /-- Whether `Pool.close` ran. A closed pool connects no more. -/
  closed : IO.Ref Bool

/-- The connection in `slot`, replaced first if it was lost. Other handlers wait meanwhile. A
closed pool gives an error, so a request that outlives `Pool.close` starts no new task. -/
def Pool.connection (pool : Pool) (slot : Slot) (readOnly : Bool) : IO Connection := do
  let found ←
    slot.atomically do
        -- Read under the slot's lock, which `Pool.close` takes after it sets the flag.
        if ← pool.closed.get then
          return Except.error (IO.userError "the pool is closed")
        if let some connection := (← get) then
          if ← connection.usable then
            return Except.ok connection
        match
          ←
            (Connection.connect pool.conninfo.reveal readOnly pool.timeoutMs
                  pool.maxPrepared).toBaseIO with
        | .ok connection =>
          set (some connection)
          return .ok connection
        | .error error =>
          return .error error
  IO.ofExcept found

/-- The next connection of `slots`, in turn. -/
def Pool.next (pool : Pool) (slots : Array Slot) (readOnly : Bool) : Async Connection := do
  let turn ← pool.turn.modifyGet fun n => (n, n + 1)
  let some slot := slots[turn % slots.size]?
    | throw (IO.userError "the pool has no connections")
  pool.connection slot readOnly

/-- Runs `s` on the next connection of `slots`. A refusal by the server comes back as a value. -/
def Pool.run (pool : Pool) (slots : Array Slot) (readOnly : Bool) (s : Statement) : Async Answer :=
  do
  (← pool.next slots readOnly).ask s

/-- Runs `ss` in one transaction on the next ordinary session. -/
def Pool.runAll (pool : Pool) (ss : List Statement) : Async (Except DbError (List Rows)) := do
  (← pool.next pool.writers false).askAll ss

/-- Connects `size` read-only sessions and `size` ordinary ones. It fails when the server can't be
reached, so a wrong connection string stops the program at startup. Postgres cancels a statement
that runs longer than `timeoutMs` milliseconds, with SQLSTATE `57014`, and the session stays
usable. The default is the five seconds a request gets. Each session prepares up to `maxPrepared`
SQL texts, and parses any text past that on every use. -/
def Pool.connect (conninfo : Secret String) (size : Nat := 4) (timeoutMs : UInt32 := 5000)
    (maxPrepared : Nat := 256) : IO Pool := do
  let fill (readOnly : Bool) : IO (Array Slot) :=
    (Array.range (max size 1)).mapM fun _ => do
      Std.Mutex.new (some (← Connection.connect conninfo.reveal readOnly timeoutMs maxPrepared))
  return { conninfo, readers := ← fill true, writers := ← fill false, turn := ← IO.mkRef 0,
           timeoutMs, maxPrepared, closed := ← IO.mkRef false }

/-- Runs `ss` for `tenant` in one transaction on the next connection of `slots`. The tenant's
setting goes first, and its own row is left out of the answer. -/
def Pool.runFor (pool : Pool) (slots : Array Slot) (readOnly : Bool) (tenant : Tenant)
    (ss : List Statement) : Async (Except DbError (List Rows)) := do
  return (← (← pool.next slots readOnly).askAll (tenant.statement :: ss)).map List.tail

/-- The `Database` that sends `query` to the read-only sessions, and `statement` and `atomically`
to the others. With a `tenant`, each of them runs in a transaction that begins with the tenant's
setting. Without one, no setting is sent. -/
def Pool.database (pool : Pool) (tenant : Option Tenant := none) : Database :=
  match tenant with
  | none =>
    { query := pool.run pool.readers true
      statement := pool.run pool.writers false
      atomically := pool.runAll }
  | some tenant =>
    let one (slots : Array Slot) (readOnly : Bool) (s : Statement) : Async Answer := do
      return (← pool.runFor slots readOnly tenant [s]).map fun rows => rows.headD #[]
    { query := one pool.readers true
      statement := one pool.writers false
      atomically := pool.runFor pool.writers false tenant }

/-- Closes every connection and waits for their tasks to end. A program calls it before it ends,
since each connection has a task that would otherwise keep the process alive. A statement sent
after it fails. -/
def Pool.close (pool : Pool) : IO Unit := do
  pool.closed.set true
  for slot in pool.readers ++ pool.writers do
    let held ←
      slot.atomically do
          let held ← get
          set (none : Option Connection)
          return held
    if let some connection := held then
      connection.close

end Espal.Postgres
