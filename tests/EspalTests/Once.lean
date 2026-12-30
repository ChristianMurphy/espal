module

import EspalCore
import EspalJson
meta import EspalJson
import EspalRoute
meta import EspalRoute

/-!
Tests for writes under an idempotency key. `once key ss` takes effect when the key is new, and a
later use of the key gives `.repeated` and writes nothing. `keys_nodup` shows that no run commits
one key twice. `postgres-test` checks the same behavior against a real server.
-/

open Espal Routing Json

namespace OnceTests

def order (k : String) : Statement :=
  ⟨"insert into orders values ($1)", #[k]⟩

/-! ## Keys

A key holds 1 to 255 bytes. Both edges are accepted, and the empty text and 256 bytes are not. A
character of several bytes counts as its bytes. -/

#guard (IdempotencyKey.ofString? "orders.place" "a").isSome

#guard (IdempotencyKey.ofString? "orders.place" (String.ofList (List.replicate 255 'a'))).isSome

#guard (IdempotencyKey.ofString? "orders.place" "").isNone

#guard (IdempotencyKey.ofString? "orders.place" (String.ofList (List.replicate 256 'a'))).isNone

#guard (IdempotencyKey.ofString? "orders.place" (String.ofList (List.replicate 128 'é'))).isNone

def k1 : IdempotencyKey :=
  ⟨"orders.place", "k1", by decide⟩

def k2 : IdempotencyKey :=
  ⟨"orders.place", "k2", by decide⟩

/-! The same text under another scope is another key. -/

#guard k1 != ⟨"orders.cancel", "k1", by decide⟩

/-! ## What a batch's answer means -/

#guard Once.ofBatch (.ok [#[], #[#[some "1"]]]) == .ok (.fresh [#[#[some "1"]]])

#guard Once.ofBatch (.error (.unique IdempotencyKey.constraint)) == .ok .repeated

/-! A unique refusal on another constraint is the write's own, and stays a refusal. -/

#guard Once.ofBatch (.error (.unique "orders_pkey")) == .error (.unique "orders_pkey")

#guard Once.ofBatch (.error .deadlock) == .error .deadlock

/-! ## Against a world -/

/-! A new key takes effect with its statements, and is recorded. The key's own statement takes the
first answer, and its rows are left out. -/

#guard
  ((once k1 [order "a"]).eval { clock := 0, answers := [.ok #[], .ok #[#[some "7"]]] }) ==
    (.ok (.fresh [#[#[some "7"]]]),
      { clock := 0, sent := [k1.statement, order "a"], written := [k1.statement, order "a"]
        committed := [k1.statement, order "a"], keys := [k1] })

/-! A key the world holds is a repeat. Nothing takes effect and no answer is used. -/

#guard
  ((once k1 [order "a"]).eval { clock := 0, answers := [.ok #[]], keys := [k1] }) ==
    (.ok .repeated,
      { clock := 0, answers := [.ok #[]], sent := [k1.statement, order "a"]
        written := [k1.statement, order "a"], keys := [k1] })

/-! A refused write records no key, so the same key works on the next try. -/

def twice : Eff (Except DbError Once × Except DbError Once) := do
  let first ← once k1 [order "a"]
  let second ← once k1 [order "a"]
  return (first, second)

#guard
  (twice.eval { clock := 0, answers := [.ok #[], .error .deadlock] }).1 ==
    (.error .deadlock, .ok (.fresh [#[]]))

#guard (twice.eval { clock := 0, answers := [.ok #[], .error .deadlock] }).2.keys == [k1]

/-! The key's own statement can be refused too. The write's statement then takes no answer. -/

#guard
  (twice.eval { clock := 0, answers := [.error .deadlock, .ok #[], .ok #[#[some "7"]]] }).1 ==
    (.error .deadlock, .ok (.fresh [#[#[some "7"]]]))

#guard
  ((once k1 [order "a"]).eval { clock := 0, answers := [.error .deadlock, .ok #[]] }).2 ==
    { clock := 0, answers := [.ok #[]], sent := [k1.statement, order "a"]
      written := [k1.statement, order "a"] }

/-! A retry after a success is a repeat, and the write is in effect once. -/

#guard (twice.eval { clock := 0 }).1 == (.ok (.fresh [#[]]), .ok .repeated)

#guard (twice.eval { clock := 0 }).2.committed == [k1.statement, order "a"]

/-! Another key writes again. -/

#guard ((once k2 [order "b"]).eval { clock := 0, keys := [k1] }).2.keys == [k1, k2]

/-! A key with no statements is still recorded once. -/

#guard
  ((once k1 []).eval { clock := 0 }) ==
    (.ok (.fresh []),
      { clock := 0, sent := [k1.statement], written := [k1.statement], committed := [k1.statement]
        keys := [k1] })

/-! A key with no statements can still be refused, and is then not recorded. -/

#guard
  ((once k1 []).eval { clock := 0, answers := [.error .deadlock] }) ==
    (.error .deadlock, { clock := 0, sent := [k1.statement], written := [k1.statement] })

/-! A refusal that names the key's constraint stays a refusal for a key the world doesn't hold.
Only a held key is a repeat. -/

#guard
  ((once k1 []).eval { clock := 0, answers := [.error (.unique IdempotencyKey.constraint)] }).1 ==
    .error (.unique IdempotencyKey.constraint)

/-! The theorems carry this to every program and every world. -/

example (world : World) (h : world.keys.Nodup) : (twice.eval world).2.keys.Nodup :=
  keys_nodup world h

example (world : World) (h : k1 ∈ world.keys) :
    ((once k1 [order "a"]).eval world).1 = .ok .repeated :=
  (once_repeated k1 [order "a"] world h).1

/-! ## In a handler -/

inductive PlaceError where
  | badKey
  | failed

attribute [status 400] PlaceError.badKey

attribute [status 503] PlaceError.failed

deriving instance Problem, BEq for PlaceError

deriving instance BEq for Except

@[budget]
def place (_ : Public) (key : String) : Fails PlaceError Text := do
  let some key := IdempotencyKey.ofString? "orders.place" key
    | throw .badKey
  match ← once key [order key.key, order "audit"] with
  | .ok (.fresh _) =>
    return "placed"
  | .ok .repeated =>
    return "already placed"
  | .error _ =>
    throw .failed

/-- info: OnceTests.place.budget (x✝ : Public) (key : String) : Costs (ExceptT.run (place x✝ key)) 3 -/
#guard_msgs in
#check place.budget

#guard ((place {} "k1").run.value { clock := 0 }) == .ok "placed"

#guard ((place {} "k1").run.value { clock := 0, keys := [k1] }) == .ok "already placed"

#guard ((place {} "").run.value { clock := 0 }) == .error .badKey

#guard ((place {} "k1").run.value { clock := 0, answers := [.error .timeout] }) == .error .failed

api Orders where
  POST "/orders/:key" => place

/-! A `GET` row refuses `once`, as it refuses any write. -/

/--
error: `OnceTests.place` answers a `GET` or `HEAD` request, which must leave the database as it was, and it sends
  once key [order key.key, order "audit"]
which may write.
Read with `query`, or give the route another method.
-/
#guard_msgs in
api Writes where
  GET "/orders/:key/place" => place

end OnceTests
