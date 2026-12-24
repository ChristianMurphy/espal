module

import EspalCore
import EspalJson
meta import EspalJson
import EspalRoute
meta import EspalRoute
import Plausible

/-!
Tests for the `If-None-Match` header. A `GET` whose tagged reply matches the header gets `304`
with the tag and no body. A handler argument of type `IfAbsent` reads `If-None-Match: *` on a
write, and a request without it gets `428`. `postgres-test` checks that one of several racing
inserts of one row wins.
-/

open Espal Routing Json

namespace IfNoneMatchTests

/-! ## What the header lists -/

#guard IfNoneMatch.parse? "*" == some .any

#guard IfNoneMatch.parse? " *\t" == some .any

#guard IfNoneMatch.parse? "\"1\", \"2\"" == some (.versions [1, 2])

/-! The comparison is weak, so a weak tag names its version too. `If-Match` leaves it out. -/

#guard IfNoneMatch.parse? "W/\"1\", \"2\"" == some (.versions [1, 2])

#guard IfMatch.parse? "W/\"1\", \"2\"" == some (.versions [2])

/-! A tag that isn't a version, and a version with leading zeros, are well formed and list
nothing. -/

#guard IfNoneMatch.parse? "\"abc\"" == some (.versions [])

#guard IfNoneMatch.parse? "W/\"007\"" == some (.versions [])

/-! Text that isn't `*` or a list of tags lists nothing at all. -/

#guard IfNoneMatch.parse? "" == none

#guard IfNoneMatch.parse? "," == none

#guard IfNoneMatch.parse? "7" == none

#guard IfNoneMatch.parse? "*, \"1\"" == none

#guard IfNoneMatch.parse? "w/\"1\"" == none

#guard IfNoneMatch.parse? "\"1" == none

#guard IfNoneMatch.any.matches 3

#guard (IfNoneMatch.versions [1, 3]).matches 3

#guard !(IfNoneMatch.versions [1, 3]).matches 2

#guard !(IfNoneMatch.versions []).matches 0

/-! `IfNoneMatch.parse?_toString` and `parse?_weak` cover one printed tag. No proof covers a
printed list, so a property checks a list that mixes weak and strong tags. -/

def readsBack (tags : List (Bool × Nat)) : Bool :=
  tags.isEmpty ||
    IfNoneMatch.parse?
        (", ".intercalate
          (tags.map fun (weak, v) => (if weak then "W/" else "") ++ (ETag.mk v).toString)) ==
      some (.versions (tags.map (·.2)))

/-- Versions at the edges of digit counts and of machine integers. -/
local instance (priority := high) : Plausible.Arbitrary Nat where
  arbitrary :=
    Plausible.Gen.elements [0, 1, 9, 10, 99, 100, 255, 2 ^ 31, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 30]
      (by decide)

/-- info: Unable to find a counter-example -/
#guard_msgs in
#eval
  Plausible.Testable.check (∀ tags : List (Bool × Nat), readsBack tags = true)
    { numInst := 1000, randomSeed := some 2026 }

/-! ## A reply against the header -/

def tagged : Reply :=
  toReply (⟨⟨7⟩, ("seven" : Text)⟩ : Tagged Text)

/-- The status, the `ETag` header and the body size of `tagged` for the lines `values`. -/
def seen (values : List String) : UInt16 × Option String × Nat :=
  let reply := tagged.conditional values
  (reply.status, reply.headers.lookup "etag", reply.body.size)

/-! A match gives `304` with the tag and no body. -/

#guard seen ["\"7\""] == (304, some "\"7\"", 0)

#guard seen ["W/\"7\""] == (304, some "\"7\"", 0)

#guard seen ["*"] == (304, some "\"7\"", 0)

#guard seen ["\"6\", \"7\""] == (304, some "\"7\"", 0)

/-! Several lines are one list. -/

#guard seen ["\"6\"", "\"7\""] == (304, some "\"7\"", 0)

/-! Another version, no line, and a tag that isn't a version leave the reply as it was. -/

#guard seen ["\"6\""] == (200, some "\"7\"", 5)

#guard seen [] == (200, some "\"7\"", 5)

#guard seen ["\"07\""] == (200, some "\"7\"", 5)

/-! Lines that aren't `*` or a list of tags get `400`. -/

#guard (seen ["nonsense"]).1 == 400

#guard (seen ["\"7\"", "nonsense"]).1 == 400

/-! A reply without a tag, and one that isn't `200`, pass through whatever the header says. -/

#guard ((toReply ("plain" : Text)).conditional ["*"]).status == 200

#guard ((toReply ("plain" : Text)).conditional ["nonsense"]).status == 200

#guard ({ tagged with status := 404 }.conditional ["*"]).status == 404

/-! ## Through a route -/

structure Note where
  text : String
  deriving Json

@[budget 1]
def showNote (_ : Public) (id : Nat) : Handler (Tagged Text) := do
  let rows ← query ⟨"select version from notes where id = $1", #[toString id]⟩
  return ⟨⟨((rows[0]? >>= (·[0]?)).join.bind natOfDigits?).getD 0⟩, "a note"⟩

@[budget 1]
def listNotes (_ : Public) (page : Nat) : Handler (Tagged Text) := do
  let _ ← query ⟨"select count(*) from notes", #[toString page]⟩
  return ⟨⟨page⟩, "notes"⟩

def about (_ : Public) : Text :=
  "about"

/-- Creates the note unless it exists. A statement that returns no row found it present. -/
@[budget 1]
def create (_ : Public) (id : Nat) (_ : IfAbsent) (note : Note) :
    Fails PreconditionFailed (Tagged Note) := do
  let rows ←
    statement
        ⟨"insert into notes (id, text) values ($1, $2) on conflict (id) do nothing returning \
          version",
          #[toString id, note.text]⟩
  match (rows[0]? >>= (·[0]?)).join.bind natOfDigits? with
  | some version =>
    return ⟨⟨version⟩, note⟩
  | none =>
    throw {}

api Notes where
  GET "/notes/:id" => showNote
  GET "/notes" => listNotes
  GET "/about" => about
  PUT "/notes/:id" => create

/-- The status, the body size and the statements sent for a `GET` of `/notes/7` at version 4. -/
def get (ifNoneMatch : List String) : Option (UInt16 × Nat × Nat) :=
  (matchTable Notes.routes .get ["notes", "7"]).map fun m =>
    let (reply, after) :=
      (m.2.reply none [] { ifNoneMatch } .empty).eval
        { clock := 0, answers := [.ok #[#[some "4"]]] }
    (reply.status, reply.body.size, after.sent.length)

/-! The handler's read runs either way. A match answers `304` with no body. -/

#guard get [] == some (200, 6, 1)

#guard get ["\"4\""] == some (304, 0, 1)

#guard get ["\"3\""] == some (200, 6, 1)

#guard (get ["nonsense"]).map (fun r => (r.1, r.2.2)) == some (400, 1)

/-! A row with a query parameter is checked too. -/

#guard
  ((matchTable Notes.routes .get ["notes"]).map fun m =>
      (m.2.reply none [("page", "2")] { ifNoneMatch := ["\"2\""] } .empty).value.status) ==
    some 304

/-! A row whose reply has no tag ignores the header. -/

#guard
  ((matchTable Notes.routes .get ["about"]).map fun m =>
      (m.2.reply none [] { ifNoneMatch := ["nonsense"] } .empty).value.status) ==
    some 200

/-! ## A write to an absent row -/

/-- The status and the statements sent for a `PUT` to `/notes/7` with the `If-None-Match` lines
`ifNoneMatch`, where the database answers `rows`. -/
def put (ifNoneMatch : List String) (rows : Rows) : Option (UInt16 × Nat) :=
  (matchTable Notes.routes .put ["notes", "7"]).map fun m =>
    let (reply, after) :=
      (m.2.reply none [] { contentType := some "application/json", ifNoneMatch }
            "{\"text\":\"new\"}".toUTF8).eval
        { clock := 0, answers := [.ok rows] }
    (reply.status, after.sent.length)

/-! A row that comes back was created. No row means the note exists, which is `412`. -/

#guard put ["*"] #[#[some "1"]] == some (200, 1)

#guard put ["*"] #[] == some (412, 1)

/-! A request without the header gets `428`. A list of tags, and other text, get `400`. None of
them sends a statement. -/

#guard put [] #[#[some "1"]] == some (428, 0)

#guard put ["\"1\""] #[#[some "1"]] == some (400, 0)

#guard put ["nonsense"] #[#[some "1"]] == some (400, 0)

#guard put ["*", "\"1\""] #[#[some "1"]] == some (400, 0)

/-! The `428` problem names the header the write needs. -/

#guard
  (String.fromUTF8? Reply.ifNoneMatchRequired.body).map (·.contains "If-None-Match") == some true

/-! A link leaves the precondition out. -/

#guard pathTo create 7 == ["notes", "7"]

/-! ## Rows the command refuses -/

def peek (_ : Public) (mark : IfAbsent) : Text :=
  if mark == {} then "peek" else ""

/--
error: handler `IfNoneMatchTests.peek` takes `mark : IfAbsent`, which the `If-None-Match` header fills.
Only a POST, PUT or PATCH row takes one, and this row is DELETE.
-/
#guard_msgs in
api Peek where
  DELETE "/peek" => peek

def twice (_ : Public) (first second : IfAbsent) : Text :=
  if first == second then "same" else "other"

/--
error: handler `IfNoneMatchTests.twice` takes `first` and `second` as `IfAbsent` values, and a request states one `If-None-Match` precondition.
-/
#guard_msgs in
api Twice where
  PUT "/twice" => twice

def both (_ : Public) (allowed : IfMatch) (mark : IfAbsent) : Text :=
  if mark == {} then allowed.param else ""

/--
error: handler `IfNoneMatchTests.both` takes `allowed : IfMatch` and `mark : IfAbsent`, and an `api` row checks one of the two headers.
-/
#guard_msgs in
api Both where
  PUT "/both" => both

end IfNoneMatchTests
