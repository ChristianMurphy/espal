module

import EspalJson
meta import EspalJson
import EspalRoute
meta import EspalRoute

/-!
Tests for `Page` and `PageSize`. A handler that lists a collection answers with its items, and
with a `Link` header that names the next page when one exists. The `limit` parameter fills a
`PageSize`, which is 25 when the request names none and at most 100.
-/

open Espal Routing Json

namespace ApiPageTests

structure User where
  id : Int32
  name : String
  deriving Json

/-- Forty users, numbered from 1. -/
def users : List User :=
  (List.range 40).map fun i => ⟨(i + 1).toInt32, s!"user {i + 1}"⟩

/-- The link to the page after the user numbered `after`. -/
def nextPage (limit : PageSize) (after : Nat) : Link :=
  ⟨["users"], Query.with "limit" limit (Query.with "after" after [])⟩

def listUsers (_ : Public) (limit : PageSize) (after : Option Nat) : Page User :=
  let rest := users.drop (after.getD 0)
  ⟨rest.take limit.val,
    if rest.length > limit.val then some (nextPage limit (after.getD 0 + limit.val)) else none⟩

api Users where
  GET "/users" => listUsers

/-- The status, `Link` header and number of items that `GET /users` answers `query` with. -/
def get (query : Query) : Option (UInt16 × Option String × Nat) := do
  let reply ← Users.reply? .get ["users"] query
  let text ← String.fromUTF8? reply.body
  let items ← (Json.parse text).toOption.bind (·.getArr?.toOption)
  return (reply.status, (reply.headers.find? (·.1 == "link")).map (·.2), items.size)

/-! A request that names no size gets 25 items and a link to the rest. -/

#guard get [] == some (200, some "</users?limit=25&after=25>; rel=\"next\"", 25)

/-! Following the link gives the last page, which has no `Link` header. -/

#guard get [("limit", "25"), ("after", "25")] == some (200, none, 15)

/-! A size above 100 reads as 100, zero reads as 1, and a malformed size reads as 25. -/

#guard get [("limit", "1000")] == some (200, none, 40)

#guard get [("limit", "0")] == some (200, some "</users?limit=1&after=1>; rel=\"next\"", 1)

#guard get [("limit", "many")] == some (200, some "</users?limit=25&after=25>; rel=\"next\"", 25)

#guard get [("limit", "-3")] == some (200, some "</users?limit=25&after=25>; rel=\"next\"", 25)

#guard get [("limit", "100")] == some (200, none, 40)

#guard get [("limit", "39")] == some (200, some "</users?limit=39&after=39>; rel=\"next\"", 39)

#guard get [("limit", "40")] == some (200, none, 40)

/-! The bounds of a page size. -/

#guard (PageSize.ofNat 0).val == 1

#guard (PageSize.ofNat 1).val == 1

#guard (PageSize.ofNat 100).val == 100

#guard (PageSize.ofNat 101).val == 100

#guard PageSize.default.val == 25

/-! A value in the link can't close the `<` and `>` part of the header or add a line to it. -/

#guard
  (toReply
        (⟨([] : List User), some ⟨["a>b", "c\r\nx: y"], [("k>", "v\r\n>")]⟩⟩ :
          Page User)).headers ==
    [("link", "</a%3Eb/c%0D%0Ax:%20y?k%3E=v%0D%0A%3E>; rel=\"next\"")]

/-! The link in the header reaches the same route, with the arguments it was built from. -/

#guard
  ((matchTable Users.routes .get (nextPage (.ofNat 10) 20).path).map fun (_, endpoint) =>
      (endpoint.reply none (nextPage (.ofNat 10) 20).query {} .empty).value.body) ==
    some (toReply (listUsers {} (.ofNat 10) (some 20))).body

/-! The last page answers exactly as its items do. -/

#guard (toReply (⟨users.take 2, none⟩ : Page User)).headers == (toReply (users.take 2)).headers

end ApiPageTests
