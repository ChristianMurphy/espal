module

import Espal
meta import Espal

/-!
Tests for list handlers that a cursor continues. A handler takes an `After` and returns a
`Paged`, and the table signs each next position into the `Link` header. The tests use a pager
that writes its scope in the clear, since a compile-time test can't compute a MAC.
-/

open Espal Routing Json

namespace ApiPagedTests

/-- A pager for tests. Its cursor is a hash of the scope, the expiry and the position, joined by
`.`, with no MAC. -/
def plain : Pager where
  sign scope expires position :=
    s!"{Hashable.hash (reprStr scope)}.{expires}.{Base64Url.encode position}"
  verify scope seconds text :=
    match text.splitOn "." with
    | [tag, expires, position] =>
      match expires.toNat?, Base64Url.decode? position with
      | some expires, some bytes =>
        if tag != toString (Hashable.hash (reprStr scope)) then .error .forged
        else if seconds < expires then .ok bytes else .error .expired
      | _, _ => .error .malformed
    | _ => .error .malformed

structure User where
  id : Int32
  role : String
  deriving Json

/-- Twenty-five users, numbered from 1. Every third one is an admin. -/
def users : List (Nat × User) :=
  (List.range 25).map fun i => (i + 1, ⟨(i + 1).toInt32, if i % 3 == 0 then "admin" else "user"⟩)

/-- The page of `rows` after the row numbered `after`. -/
def pageOf (rows : List (Nat × User)) (limit : PageSize) (after : After Nat) : Paged User Nat :=
  let rest := rows.filter (·.1 > after.position?.getD 0)
  let items := rest.take limit.val
  ⟨items.map (·.2), if rest.length > limit.val then items.getLast?.map (·.1) else none⟩

def listUsers (_ : Public) (limit : PageSize) (after : After Nat) (role : Option String) :
    Paged User Nat :=
  pageOf (users.filter fun row => role.all (· == row.2.role)) limit after

def listAdmins (_ : Public) (limit : PageSize) (after : After Nat) : Eff (Paged User Nat) :=
  pure (pageOf (users.filter (·.2.role == "admin")) limit after)

inductive ListError where
  | closed

attribute [status 409] ListError.closed

deriving instance Problem for ListError

def listOrg (member : Member) (org : Nat) (after : After (Nat × String)) :
    Fails ListError (Paged User (Nat × String)) :=
  if org == 0 then throw .closed
  else
    let start := (after.position?.map (·.1)).getD 0
    return ⟨(users.filter (·.1 > start)).take 20 |>.map (·.2),
      if start == 0 then some (20, member.tenant.id) else none⟩

api Site where
  GET "/users" => listUsers
  GET "/admins" => listAdmins
  GET "/orgs/:org/users" => listOrg

def ada : Identity :=
  ⟨⟨"acme", by decide⟩, "ada"⟩

def bob : Identity :=
  ⟨⟨"globex", by decide⟩, "bob"⟩

/-- What a reply shows a test: its status, how many items its body lists, and the path and
query of its next link. -/
structure Seen where
  status : UInt16
  items : Nat
  next : Option (List String × Query)
  deriving BEq, Repr

/-- The path and query in a `Link` header. The tests' values need no percent-decoding. -/
def linkOf (header : String) : Option (List String × Query) := do
  let url := ((header.splitOn ">").headD "").drop 1 |>.toString
  let (path, query) :=
    match url.splitOn "?" with
    | [path, query] => (path, query)
    | _ => (url, "")
  let pairs ←
    (query.splitOn "&").filter (· != "") |>.mapM fun pair =>
        match pair.splitOn "=" with
        | [name, value] => some (name, value)
        | _ => none
  return ((path.splitOn "/").filter (· != ""), pairs)

/-- The reply to `GET path` with `query`, at the clock's second `seconds`. -/
def get (path : List String) (query : Query) (seconds : Nat := 0)
    (identity : Option Identity := none) (pager : Option Pager := some plain) : Option Seen := do
  let reply ←
    Site.reply? .get path query (world := { clock := seconds * 1000 }) (identity := identity)
        (pager := pager)
  let text ← String.fromUTF8? reply.body
  let items := ((Json.parse text).toOption.bind (·.getArr?.toOption)).map (·.size)
  return ⟨reply.status, items.getD 0, (reply.headers.find? (·.1 == "link")).bind (linkOf ·.2)⟩

/-- The sizes of the pages from `query` on, following each next link, for at most `fuel` pages. -/
def walk (path : List String) (query : Query) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    match get path query with
    | some ⟨200, items, some (_, next)⟩ => items :: walk path next fuel
    | some ⟨200, items, none⟩ => [items]
    | _ => []

/-! Following each next link reads the whole list, in pages of the asked size. -/

#guard walk ["users"] [("limit", "10")] 9 == [10, 10, 5]

#guard walk ["users"] [] 9 == [25]

#guard walk ["users"] [("limit", "4"), ("role", "admin")] 9 == [4, 4, 1]

#guard walk ["admins"] [("limit", "3")] 9 == [3, 3, 3]

/-! A next link keeps the request's path and query, and adds a cursor at the end. -/

#guard
  ((get ["users"] [("limit", "10"), ("role", "user")]).bind (·.next)).map
      (fun (path, query) => (path, query.map (·.1))) ==
    some (["users"], ["limit", "role", "cursor"])

/-- The first page's next link for `query`. -/
def nextOf (path : List String) (query : Query) (identity : Option Identity := none) : Query :=
  (((get path query (identity := identity)).bind (·.next)).map (·.2)).getD []

/-- The cursor in the first page's next link for `query`. -/
def cursorOf (path : List String) (query : Query) (identity : Option Identity := none) : String :=
  ((nextOf path query identity).find? (·.1 == "cursor")).map (·.2) |>.getD ""

/-! A cursor is refused under another filter, on another path and after its expiry. -/

#guard (get ["users"] (nextOf ["users"] [("limit", "10")])).map (·.status) == some 200

#guard
  (get ["users"]
          [("limit", "10"), ("role", "admin"),
            ("cursor", cursorOf ["users"] [("limit", "10")])]).map
      (·.status) ==
    some 400

#guard
  (get ["admins"] [("limit", "10"), ("cursor", cursorOf ["users"] [("limit", "10")])]).map
      (·.status) ==
    some 400

#guard
  (get ["users"] (nextOf ["users"] [("limit", "10")]) (seconds := 86399)).map (·.status) == some 200

#guard
  (get ["users"] (nextOf ["users"] [("limit", "10")]) (seconds := 86400)).map (·.status) == some 400

/-! A client can change the page size between pages. -/

#guard
  get ["users"] [("limit", "3"), ("cursor", cursorOf ["users"] [("limit", "10")])] ==
    some
      ⟨200, 3,
        (get ["users"] [("limit", "3"), ("cursor", cursorOf ["users"] [("limit", "10")])]).bind
          (·.next)⟩

#guard
  walk ["users"] [("limit", "3"), ("cursor", cursorOf ["users"] [("limit", "10")])] 9 ==
    [3, 3, 3, 3, 3]

/-! Text that isn't a cursor, and a second cursor, get `400`. -/

#guard (get ["users"] [("cursor", "nonsense")]).map (·.status) == some 400

#guard (get ["users"] [("cursor", "")]).map (·.status) == some 400

#guard
  (get ["users"]
          [("limit", "10"), ("cursor", cursorOf ["users"] [("limit", "10")]),
            ("cursor", cursorOf ["users"] [("limit", "10")])]).map
      (·.status) ==
    some 400

/-! The `400` is a problem, and the log says why the cursor was refused. -/

#guard
  ((Site.reply? .get ["users"] [("cursor", "nonsense")] (pager := some plain)).map fun reply =>
      (reply.contentType, String.fromUTF8? reply.body)) ==
    some
      ("application/problem+json",
        some
          "{\"type\":\"/problems/cursor\",\"title\":\"The cursor can't be used\",\"status\":400,\"detail\":\"Start the list again without a cursor.\"}")

/-- The lines that `GET /users` with `query` logs. -/
def logged (query : Query) (pager : Option Pager := some plain) : List String :=
  match matchTable Site.routes .get ["users"] with
  | some (_, guarded) => ((guarded.replyWith none pager query {} .empty).eval { clock := 0 }).2.logs
  | none => []

#guard logged [] == []

#guard logged [("cursor", "nonsense")] == ["paging: cursor refused, Espal.Cursor.Refusal.malformed"]

#guard
  logged [("role", "admin"), ("cursor", cursorOf ["users"] [("limit", "10")])] ==
    ["paging: cursor refused, Espal.Cursor.Refusal.forged"]

/-! A server with no pager answers `500` and logs it, with or without a cursor. -/

#guard (get ["users"] [] (pager := none)).map (·.status) == some 500

#guard logged [] (pager := none) == ["paging: the server has no pager, so it can't sign a cursor"]

/-! A member's cursor is tied to the member's tenant and to the captures in the path. -/

#guard (get ["orgs", "5", "users"] []).map (·.status) == some 401

#guard (get ["orgs", "5", "users"] [] (identity := some ada)).map (·.items) == some 20

#guard
  (get ["orgs", "5", "users"] (nextOf ["orgs", "5", "users"] [] (some ada)) (identity :=
          some ada)).map
      (fun seen => (seen.status, seen.items, seen.next.isSome)) ==
    some (200, 5, false)

#guard
  (get ["orgs", "5", "users"] (nextOf ["orgs", "5", "users"] [] (some ada)) (identity :=
          some bob)).map
      (·.status) ==
    some 400

#guard
  (get ["orgs", "6", "users"] (nextOf ["orgs", "5", "users"] [] (some ada)) (identity :=
          some ada)).map
      (·.status) ==
    some 400

/-! A handler's own error answers as its reply, and no cursor is signed. -/

#guard (get ["orgs", "0", "users"] [] (identity := some ada)).map (·.status) == some 409

/-! Positions read back what they write, and a pair keeps both parts apart. -/

#guard Position.read? (Position.write (7 : Nat)) == some (7 : Nat)

#guard Position.read? (Position.write (-7 : Int32)) == some (-7 : Int32)

#guard Position.read? (Position.write "a\x00b") == some "a\x00b"

#guard Position.read? (Position.write (("", "ab"), (3 : Nat))) == some (("", "ab"), (3 : Nat))

#guard
  Position.write (("a", "b") : String × String) != Position.write (("", "ab") : String × String)

#guard (Position.read? (π := Nat) "x".toUTF8).isNone

#guard (Position.read? (π := Nat × Nat) ⟨#[1, 1, 0, 49]⟩).isNone

/-! Only a GET row takes an `After`, and its handler returns a `Paged`. -/

def badMethod (_ : Public) (after : After Nat) : Paged User Nat :=
  ⟨[], after.position?⟩

/--
error: handler `ApiPagedTests.badMethod` takes `after : After`, which the request's cursor fills.
Only a GET or HEAD row takes one, and this row is POST.
-/
#guard_msgs in
api BadMethod where
  POST "/users" => badMethod

def badResult (_ : Public) (after : After Nat) : Text :=
  s!"{after.position?}"

/--
error: handler `ApiPagedTests.badResult` takes `after : After` and returns `Text`.
A handler that takes an `After` returns a `Paged`, alone or in `Eff` or `Fails`.
-/
#guard_msgs in
api BadResult where
  GET "/users" => badResult

def twice (_ : Public) (first : After Nat) (second : After Nat) : Paged User Nat :=
  ⟨[], first.position? <|> second.position?⟩

/--
error: handler `ApiPagedTests.twice` takes `first` and `second` as `After` values, and a request sends one cursor.
-/
#guard_msgs in
api Twice where
  GET "/users" => twice

end ApiPagedTests
