module

import EspalCore
import EspalJson
meta import EspalJson
import EspalRoute
meta import EspalRoute

/-!
Tests for a handler argument of type `IdempotencyKey`, which an `api` row fills from the
`Idempotency-Key` header. The key's scope is the row's method and path. A request without one
usable key gets `400`, and the handler doesn't run.
-/

open Espal Routing Json

namespace ApiKeyTests

/-! ## Reading the header

Exactly one value is accepted, and its text is the key, unchanged. -/

def keyOf (values : List String) : Option (String × String) :=
  match IdempotencyKey.ofHeader "POST /orders" values with
  | .ok key => some (key.scope, key.key)
  | .error _ => none

def refusal (values : List String) : Option (UInt16 × String) :=
  match IdempotencyKey.ofHeader "POST /orders" values with
  | .ok _ => none
  | .error reply => do
    return (reply.status, ← String.fromUTF8? reply.body)

#guard keyOf ["k1"] == some ("POST /orders", "k1")

#guard keyOf [] == none

#guard keyOf ["k1", "k1"] == none

#guard keyOf [""] == none

#guard (keyOf [String.ofList (List.replicate 255 'a')]).isSome

#guard keyOf [String.ofList (List.replicate 256 'a')] == none

/-! A quoted value and a bare one are two keys, and so are two values that differ by a space or
by letter case. -/

#guard keyOf ["\"k1\""] == some ("POST /orders", "\"k1\"")

#guard keyOf ["k 1"] != keyOf ["k1"]

#guard keyOf ["K1"] != keyOf ["k1"]

/-! A list in one header line is one key. -/

#guard keyOf ["a, b"] == some ("POST /orders", "a, b")

#guard
  refusal [] ==
    some
      (400,
        "{\"type\":\"/problems/header\",\"title\":\"A request header is invalid\",\"status\":400,\
          \"header\":\"idempotency-key\",\"detail\":\"The header is missing.\"}")

#guard
  (refusal ["a", "b"]).map (·.2) ==
    some
      "{\"type\":\"/problems/header\",\"title\":\"A request header is invalid\",\"status\":400,\
        \"header\":\"idempotency-key\",\"detail\":\"The header appears more than once.\"}"

#guard
  (refusal [""]).map (·.2) ==
    some
      "{\"type\":\"/problems/header\",\"title\":\"A request header is invalid\",\"status\":400,\
        \"header\":\"idempotency-key\",\"detail\":\"The key must take 1 to 255 bytes.\"}"

/-! ## A table -/

structure Item where
  name : String
  deriving Json

def insert (table name : String) : Statement :=
  ⟨s!"insert into {table} values ($1)", #[name]⟩

def outcome : Except DbError Once → Text
  | .ok (.fresh _) => "placed"
  | .ok .repeated => "repeated"
  | .error _ => "refused"

@[budget 2]
def place (_ : Public) (key : IdempotencyKey) (item : Item) : Handler Text := do
  return outcome (← once key [insert "orders" item.name])

@[budget 2]
def pay (_ : Public) (id : Nat) (key : IdempotencyKey) (tip : Option Nat) : Handler Text := do
  return outcome (← once key [insert "payments" s!"{id} {tip}"])

def scopeOf (_ : Public) (id : Nat) (key : IdempotencyKey) : Text :=
  s!"{id} {key.scope}"

api Shop where
  POST "/orders" => place
  POST "/orders/:id/pay" => pay
  PUT "/scope/:id" => scopeOf

/-- The status and text of a `POST` to `path` with the header values `keys`, and the world after
it. -/
def post (path : List String) (keys : List String) (world : World := { clock := 0 })
    (query : Query := []) : Option ((UInt16 × String) × World) :=
  match matchTable Shop.routes .post path with
  | none => none
  | some (_, endpoint) =>
    let (reply, after) :=
      (endpoint.reply none query { contentType := some "application/json", idempotencyKeys := keys }
            "{\"name\":\"tea\"}".toUTF8).eval
        world
    (String.fromUTF8? reply.body).map fun text => ((reply.status, text), after)

/-! The first request under a key writes, and the world records the key under the row's scope. -/

#guard (post ["orders"] ["k1"]).map (·.1) == some (200, "placed")

#guard
  (post ["orders"] ["k1"]).map (·.2.keys.map fun key => (key.scope, key.key)) ==
    some [("POST /orders", "k1")]

/-! A retry with the same header is a repeat, and writes nothing more. -/

#guard
  (do
      let (_, world) ← post ["orders"] ["k1"]
      let (answer, after) ← post ["orders"] ["k1"] world
      return (answer, after.committed == world.committed)) ==
    some ((200, "repeated"), true)

/-! The same text on another row is a new key, since the scope names the row. A capture's value
is no part of the scope, which holds the path as the row wrote it. -/

#guard
  (do
      let (_, world) ← post ["orders"] ["k1"]
      let (answer, after) ← post ["orders", "7", "pay"] ["k1"] world (query := [("tip", "2")])
      return (answer, after.keys.map (·.scope))) ==
    some ((200, "placed"), ["POST /orders", "POST /orders/:id/pay"])

#guard
  ((matchTable Shop.routes .put ["scope", "7"]).bind fun m =>
      String.fromUTF8? (m.2.reply none [] { idempotencyKeys := ["k"] } .empty).value.body) ==
    some "7 PUT /scope/:id"

/-! A request with no key, two keys or an empty key gets `400`, and the handler sends nothing. -/

#guard (post ["orders"] []).map (fun r => (r.1.1, r.2.sent)) == some (400, [])

#guard (post ["orders"] ["a", "b"]).map (fun r => (r.1.1, r.2.sent)) == some (400, [])

#guard (post ["orders"] [""]).map (fun r => (r.1.1, r.2.sent)) == some (400, [])

/-! The key is checked before a query parameter and before the body. -/

#guard
  (post ["orders", "7", "pay"] [] (query := [("tip", "x")])).map
      (fun r => r.1.2.startsWith "{\"type\":\"/problems/header\"") ==
    some true

/-! ## Links

A link to a handler leaves the key out, as it leaves out the body. -/

#guard pathTo pay 7 == ["orders", "7", "pay"]

#guard linkTo pay 7 (some 2) == ⟨["orders", "7", "pay"], [("tip", "2")]⟩

/--
info: ApiKeyTests.Shop.linkTo_pay (id : Nat) (tip : Option Nat) (head : Head) (bytes : ByteArray) :
  Option.map (fun m => m.snd.reply none (linkTo pay id tip).query head bytes)
      (matchTable Shop.routes Std.Http.Method.post (linkTo pay id tip).path) =
    some
      ((Endpoint.noBody fun query head =>
            withKey "POST /orders/:id/pay" head fun key => ToAnswer.answer (pay { } id key tip)).reply
        [] head bytes)
-/
#guard_msgs in
#check Shop.linkTo_pay

/-! ## Rows the command refuses -/

def peek (_ : Public) (key : IdempotencyKey) : Text :=
  key.key

/--
error: handler `ApiKeyTests.peek` takes the idempotency key `key`, which the `Idempotency-Key` header fills.
Only a POST, PUT or PATCH row takes one, and this row is GET.
-/
#guard_msgs in
api Peek where
  GET "/peek" => peek

/--
error: handler `ApiKeyTests.peek` takes the idempotency key `key`, which the `Idempotency-Key` header fills.
Only a POST, PUT or PATCH row takes one, and this row is DELETE.
-/
#guard_msgs in
api Drop where
  DELETE "/peek" => peek

def both (_ : Public) (first second : IdempotencyKey) : Text :=
  first.key ++ second.key

/--
error: handler `ApiKeyTests.both` takes `first` and `second` as idempotency keys, and a request sends one `Idempotency-Key` header.
-/
#guard_msgs in
api Both where
  POST "/both" => both

end ApiKeyTests
