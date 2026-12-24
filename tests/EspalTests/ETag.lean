module

import EspalCore
import EspalJson
meta import EspalJson
import EspalRoute
meta import EspalRoute
import Plausible

/-!
Tests for entity tags and the `If-Match` header. A tag is a row's version in quotes, and has one
spelling. A handler argument of type `IfMatch` reads the header, a request without it gets `428`,
and a `Tagged` reply sends the tag. `postgres-test` checks that one of several racing updates
with the same tag wins.
-/

open Espal Routing Json

namespace ETagTests

/-! ## Tags -/

#guard (ETag.mk 7).toString == "\"7\""

#guard (ETag.mk 0).toString == "\"0\""

#guard ETag.parse? "\"7\"" == some ⟨7⟩

#guard ETag.parse? "\"18446744073709551616\"" == some ⟨2 ^ 64⟩

/-! Leading zeros, a weak tag, missing quotes and other text spell no tag. -/

#guard ETag.parse? "\"007\"" == none

#guard ETag.parse? "W/\"7\"" == none

#guard ETag.parse? "7" == none

#guard ETag.parse? "\"7" == none

#guard ETag.parse? "\"\"" == none

#guard ETag.parse? "\"" == none

#guard ETag.parse? "" == none

#guard ETag.parse? "\"7\" " == none

#guard ETag.parse? "\"7\"\"" == none

#guard ETag.parse? "\"+7\"" == none

/-! ## The header value -/

#guard IfMatch.parse? "*" == some .any

#guard IfMatch.parse? " *\t" == some .any

#guard IfMatch.parse? "\"1\"" == some (.versions [1])

#guard IfMatch.parse? "\"1\", \"2\"" == some (.versions [1, 2])

#guard IfMatch.parse? "\"1\",\"2\"" == some (.versions [1, 2])

#guard IfMatch.parse? " \"1\"\t,\t\"2\" " == some (.versions [1, 2])

/-! An empty element is allowed between commas. -/

#guard IfMatch.parse? ",\"1\",, \"2\"," == some (.versions [1, 2])

/-! A weak tag, a tag that isn't a version, and a version with leading zeros are well formed
and allow nothing. -/

#guard IfMatch.parse? "W/\"1\", \"2\"" == some (.versions [2])

#guard IfMatch.parse? "\"abc\"" == some (.versions [])

#guard IfMatch.parse? "\"007\"" == some (.versions [])

#guard IfMatch.parse? "\"\"" == some (.versions [])

/-! A comma inside a tag's quotes is part of the tag. -/

#guard IfMatch.parse? "\"1,2\", \"3\"" == some (.versions [3])

/-! Text that isn't `*` or a list of tags is refused. -/

#guard IfMatch.parse? "" == none

#guard IfMatch.parse? "," == none

#guard IfMatch.parse? "1" == none

#guard IfMatch.parse? "\"1\" \"2\"" == none

#guard IfMatch.parse? "\"1" == none

#guard IfMatch.parse? "\"1\"x" == none

#guard IfMatch.parse? "*, \"1\"" == none

#guard IfMatch.parse? "\"1\", *" == none

#guard IfMatch.parse? "**" == none

#guard IfMatch.parse? "w/\"1\"" == none

#guard IfMatch.parse? "W\"1\"" == none

#guard IfMatch.parse? "\"a b\"" == none

#guard IfMatch.parse? "\"a\\\"b\"" == none

/-! `IfMatch.parse?_toString` covers one printed tag. No proof covers a printed list, so a
property checks it on generated versions. -/

def readsBack (versions : List Nat) : Bool :=
  versions.isEmpty ||
    IfMatch.parse? (", ".intercalate (versions.map fun v => (ETag.mk v).toString)) ==
      some (.versions versions)

/-- Versions at the edges of digit counts and of machine integers. -/
local instance (priority := high) : Plausible.Arbitrary Nat where
  arbitrary :=
    Plausible.Gen.elements [0, 1, 9, 10, 99, 100, 255, 2 ^ 31, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 30]
      (by decide)

/-- info: Unable to find a counter-example -/
#guard_msgs in
#eval
  Plausible.Testable.check (∀ versions : List Nat, readsBack versions = true)
    { numInst := 1000, randomSeed := some 2026 }

/-! ## What the header allows -/

#guard IfMatch.any.admits 3

#guard (IfMatch.versions [1, 3]).admits 3

#guard !(IfMatch.versions [1, 3]).admits 2

#guard !(IfMatch.versions []).admits 0

#guard IfMatch.any.param == "*"

#guard (IfMatch.versions [1, 30]).param == "{1,30}"

#guard (IfMatch.versions []).param == "{}"

/-! ## The header's lines -/

def allowed (values : List String) : Option IfMatch :=
  match IfMatch.ofHeader values with
  | .ok allowed => some allowed
  | .error _ => none

def refusal (values : List String) : Option UInt16 :=
  match IfMatch.ofHeader values with
  | .ok _ => none
  | .error reply => some reply.status

#guard allowed ["\"1\""] == some (.versions [1])

/-! Several lines are one list. -/

#guard allowed ["\"1\"", "\"2\", \"3\""] == some (.versions [1, 2, 3])

#guard refusal [] == some 428

#guard refusal ["nonsense"] == some 400

#guard refusal ["*", "\"1\""] == some 400

#guard refusal [""] == some 400

/-! ## Replies -/

#guard (toReply (Tagged.mk ⟨7⟩ (Text.mk "hi"))).headers == [("etag", "\"7\"")]

#guard (toReply (Tagged.mk ⟨7⟩ (Text.mk "hi"))).status == 200

#guard (toReply PreconditionFailed.mk).status == 412

/-! ## A table -/

structure Note where
  text : String
  deriving Json

/-- Renames the note at an allowed version, and answers with its new tag. A statement that
returns no row found no such note at an allowed version. -/
@[budget 1]
def rename (_ : Public) (id : Nat) (allowed : IfMatch) (note : Note) :
    Fails PreconditionFailed (Tagged Note) := do
  let rows ←
    statement
        ⟨"update notes set text = $1, version = version + 1 where id = $2 and \
          ($3 = '*' or version = any(nullif($3, '*')::bigint[])) returning version",
          #[note.text, toString id, allowed.param]⟩
  match (rows[0]? >>= (·[0]?)).join.bind natOfDigits? with
  | some version =>
    return ⟨⟨version⟩, note⟩
  | none =>
    throw {}

@[budget 1]
def remove (_ : Public) (id : Nat) (allowed : IfMatch) : Handler Text := do
  let _ ← statement ⟨"delete from notes where id = $1", #[toString id, allowed.param]⟩
  return "removed"

@[budget 3]
def replace (_ : Public) (id : Nat) (key : IdempotencyKey) (allowed : IfMatch) : Handler Text := do
  let _ ← once key [⟨"update notes set text = '' where id = $1", #[toString id, allowed.param]⟩]
  return "replaced"

api Notes where
  PUT "/notes/:id" => rename
  DELETE "/notes/:id" => remove
  POST "/notes/:id/replace" => replace

/-- The status, the `ETag` header and the statements sent for a `PUT` to `/notes/7` with the
`If-Match` lines `ifMatch`, where the database answers `rows`. -/
def put (ifMatch : List String) (rows : Rows) : Option (UInt16 × Option String × List Statement) :=
  match matchTable Notes.routes .put ["notes", "7"] with
  | none => none
  | some (_, endpoint) =>
    let (reply, after) :=
      (endpoint.reply none [] { contentType := some "application/json", ifMatch }
            "{\"text\":\"new\"}".toUTF8).eval
        { clock := 0, answers := [.ok rows] }
    some (reply.status, (reply.headers.find? (·.1 == "etag")).map (·.2), after.sent)

/-! A row that comes back gives `200` with the new tag, and the statement carries the header as
its parameter. -/

#guard
  (put ["\"3\""] #[#[some "4"]]).map (fun r => (r.1, r.2.1, r.2.2.map (·.params))) ==
    some (200, some "\"4\"", [#["new", "7", "{3}"]])

#guard (put ["*"] #[#[some "9"]]).map (fun r => r.2.2.map (·.params)) == some [#["new", "7", "*"]]

/-! No row means no note at an allowed version, which is `412` with no tag. -/

#guard (put ["\"3\""] #[]).map (fun r => (r.1, r.2.1)) == some (412, none)

/-! A request without the header gets `428`, a malformed one gets `400`, and neither sends a
statement. -/

#guard put [] #[#[some "4"]] == some (428, none, [])

#guard put ["nonsense"] #[#[some "4"]] == some (400, none, [])

/-! A `DELETE` row takes the header too. -/

#guard
  ((matchTable Notes.routes .delete ["notes", "7"]).map fun m =>
      (m.2.reply none [] {} .empty).value.status) ==
    some 428

#guard
  ((matchTable Notes.routes .delete ["notes", "7"]).map fun m =>
      (m.2.reply none [] { ifMatch := ["*"] } .empty).value.status) ==
    some 200

/-! A handler may take a key and a precondition. The key is checked first. -/

def replaceStatus (head : Head) : Option UInt16 :=
  (matchTable Notes.routes .post ["notes", "7", "replace"]).map fun m =>
    (m.2.reply none [] head .empty).value.status

#guard replaceStatus {} == some 400

#guard replaceStatus { idempotencyKeys := ["k"] } == some 428

#guard replaceStatus { idempotencyKeys := ["k"], ifMatch := ["\"1\""] } == some 200

/-! A link leaves the precondition out. -/

#guard pathTo rename 7 == ["notes", "7"]

/-! ## Rows the command refuses -/

def peek (_ : Public) (allowed : IfMatch) : Text :=
  allowed.param

/--
error: handler `ETagTests.peek` takes `allowed : IfMatch`, which the `If-Match` header fills.
Only a POST, PUT, PATCH or DELETE row takes one, and this row is GET.
-/
#guard_msgs in
api Peek where
  GET "/peek" => peek

def both (_ : Public) (first second : IfMatch) : Text :=
  first.param ++ second.param

/--
error: handler `ETagTests.both` takes `first` and `second` as `IfMatch` values, and a request states one `If-Match` precondition.
-/
#guard_msgs in
api Both where
  PUT "/both" => both

end ETagTests
