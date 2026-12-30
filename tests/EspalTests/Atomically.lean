module

import EspalJson
meta import EspalJson
import EspalRoute
meta import EspalRoute

/-!
Tests for refusals as values and for batches. `query?` and `statement?` return a refusal by the
database, and `atomically` sends statements that take effect together or not at all. A `World`
scripts the answers, so a test can refuse a statement. `postgres-test` checks the same behavior
against a real server.
-/

open Espal Routing Json

namespace AtomicallyTests

deriving instance BEq for Except

def key (k : String) : Statement :=
  ⟨"insert into keys values ($1)", #[k]⟩

def order (k : String) : Statement :=
  ⟨"insert into orders values ($1)", #[k]⟩

def taken : Answer :=
  .error (.unique "keys_pkey")

/-! ## The error for each SQLSTATE -/

#guard DbError.ofState "23505" "keys_pkey" "duplicate" == .unique "keys_pkey"

#guard DbError.ofState "23503" "orders_key" "missing" == .foreignKey "orders_key"

#guard DbError.ofState "23502" "uses" "null" == .notNull "uses"

#guard DbError.ofState "23514" "some" "check" == .check "some"

#guard DbError.ofState "40001" "" "retry" == .serialization

#guard DbError.ofState "40P01" "" "deadlock" == .deadlock

#guard DbError.ofState "57014" "" "cancelled" == .timeout

/-! A code beside a named one, a code in another case, and an empty code stay as they are. -/

#guard DbError.ofState "23506" "x" "m" == .other "23506" "m"

#guard DbError.ofState "40p01" "" "m" == .other "40p01" "m"

#guard DbError.ofState "" "" "m" == .other "" "m"

/-! ## Refusals as values -/

#guard ((statement? (key "a")).eval { clock := 0, answers := [taken] }).1 == taken

#guard
  ((query? (key "a")).eval { clock := 0, answers := [.ok #[#[some "1"]]] }).1 == .ok #[#[some "1"]]

/-! A refused write is recorded as sent, and not as one that took effect. -/

#guard
  ((statement? (key "a")).eval { clock := 0, answers := [taken] }).2 ==
    { clock := 0, sent := [key "a"], written := [key "a"] }

#guard
  ((statement? (key "a")).eval { clock := 0 }).2 ==
    { clock := 0, sent := [key "a"], written := [key "a"], committed := [key "a"] }

/-! A plain `statement` reads a scripted refusal as no rows, and it took no effect. -/

#guard ((statement (key "a")).eval { clock := 0, answers := [taken] }).1 == #[]

#guard ((statement (key "a")).eval { clock := 0, answers := [taken] }).2.committed == []

/-! ## Batches -/

def pair : List Statement :=
  [key "a", order "a"]

/-! An accepted batch returns the rows of each statement, and both take effect. -/

#guard
  ((atomically pair).eval
      { clock := 0, answers := [.ok #[], .ok #[#[some "1"]], .ok #[#[some "x"]]] }) ==
    (.ok [#[], #[#[some "1"]]],
      { clock := 0, answers := [.ok #[#[some "x"]]], sent := pair, written := pair,
        committed := pair })

/-! A refusal of the first or the last statement leaves nothing in effect. The statements after
the refused one take no answer. -/

#guard
  ((atomically pair).eval { clock := 0, answers := [taken, .ok #[#[some "x"]]] }) ==
    (.error (.unique "keys_pkey"),
      { clock := 0, answers := [.ok #[#[some "x"]]], sent := pair, written := pair })

#guard
  ((atomically pair).eval { clock := 0, answers := [.ok #[], taken] }) ==
    (.error (.unique "keys_pkey"), { clock := 0, sent := pair, written := pair })

/-! An empty batch asks nothing, and a batch with no scripted answers gets no rows for each. -/

#guard
  ((atomically []).eval { clock := 0, answers := [taken] }) ==
    (.ok [], { clock := 0, answers := [taken] })

#guard ((atomically pair).eval { clock := 0 }).1 == .ok [#[], #[]]

/-! The two theorems carry this to every batch and every world. -/

example (world : World) (rows : List Rows) (h : ((atomically pair).eval world).1 = .ok rows) :
    rows.length = 2 ∧ ((atomically pair).eval world).2.committed = world.committed ++ pair :=
  atomically_ok pair world rows h

example (world : World) (e : DbError) (h : ((atomically pair).eval world).1 = .error e) :
    ((atomically pair).eval world).2.committed = world.committed :=
  atomically_error pair world e h

/-! ## In a handler

A handler turns the refusal it expects into its own error, and lets any other fail the request. -/

inductive PlaceError where
  | repeated
  | failed

attribute [status 409] PlaceError.repeated

attribute [status 503] PlaceError.failed

deriving instance Problem, BEq for PlaceError

@[budget]
def place (_ : Public) (k : String) : Fails PlaceError Text := do
  match ← atomically [key k, order k] with
  | .ok _ =>
    return "placed"
  | .error (.unique _) =>
    throw .repeated
  | .error _ =>
    throw .failed

/-- info: AtomicallyTests.place.budget (x✝ : Public) (k : String) : Costs (ExceptT.run (place x✝ k)) 2 -/
#guard_msgs in
#check place.budget

#guard ((place {} "a").run.value { clock := 0 }) == .ok "placed"

#guard ((place {} "a").run.value { clock := 0, answers := [.ok #[], taken] }) == .error .repeated

#guard ((place {} "a").run.value { clock := 0, answers := [.error .deadlock] }) == .error .failed

@[budget]
def findKey (_ : Public) (k : String) : Handler Text := do
  match ← query? ⟨"select 1 from keys where key = $1", #[k]⟩ with
  | .ok rows =>
    return s!"{rows.size}"
  | .error _ =>
    return "unknown"

@[budget]
def addKey (_ : Public) (k : String) : Handler Text := do
  match ← statement? (key k) with
  | .ok _ =>
    return "added"
  | .error _ =>
    return "kept"

/-- info: AtomicallyTests.addKey.budget (x✝ : Public) (k : String) : Costs (addKey x✝ k) 1 -/
#guard_msgs in
#check addKey.budget

api Keys where
  GET "/keys/:k" => findKey
  POST "/keys/:k" => addKey
  POST "/orders/:k" => place

/-! A `GET` handler that only reads changes nothing that took effect. -/

example (k : String) (world : World) : ((findKey {} k).eval world).2.committed = world.committed :=
  (findKey.readOnly {} k).committed_eq world

/-! A `GET` row refuses `statement?` and `atomically`, as it refuses `statement`. -/

/--
error: `AtomicallyTests.addKey` answers a `GET` or `HEAD` request, which must leave the database as it was, and it sends
  statement? (key k)
which may write.
Read with `query`, or give the route another method.
-/
#guard_msgs in
api WritesOne where
  GET "/keys/:k/add" => addKey

/--
error: `AtomicallyTests.place` answers a `GET` or `HEAD` request, which must leave the database as it was, and it sends
  atomically [key k, order k]
which may write.
Read with `query`, or give the route another method.
-/
#guard_msgs in
api WritesBatch where
  GET "/orders/:k/place" => place

/-! A batch built at run time has no length for `@[budget]` to read, and the error says what to
do. -/

/--
error: `@[budget]` found no bound for `AtomicallyTests.many`, because the batch
  List.map key ks
has no length the walk can read. Write its statements out as a list, or state the handler's number with `@[budget n]`.
-/
#guard_msgs in
@[budget]
def many (_ : Public) (ks : List String) : Handler Text := do
  let _ ← atomically (ks.map key)
  return "ok"

end AtomicallyTests
