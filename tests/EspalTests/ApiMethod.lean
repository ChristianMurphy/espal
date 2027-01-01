module

import EspalJson
meta import EspalJson
import EspalRoute
meta import EspalRoute

/-!
Tests for `Api.allowed`, which lists the methods that a path answers. The server puts the list in
the `Allow` header of a `405`, and answers `404` when it is empty.
-/

open Espal Routing Json

namespace ApiMethodTests

structure Note where
  text : String
  deriving Json

def listNotes (_ : Public) : Text :=
  "notes"

def addNote (_ : Public) (note : Note) : Note :=
  note

def showNote (_ : Public) (id : Nat) : Text :=
  s!"note {id}"

def dropNote (_ : Public) (id : Nat) : Text :=
  s!"dropped {id}"

def showDraft (_ : Public) : Text :=
  "draft"

api Notes where
  GET "/notes" => listNotes
  POST "/notes" => addNote
  GET "/notes/draft" => showDraft
  GET "/notes/:id" => showNote
  DELETE "/notes/:id" => dropNote

/-! Each method appears once, in the order of its first row, and `HEAD` wherever `GET` answers. -/

#guard Notes.allowed ["notes"] == [.get, .post, .head]

#guard Notes.allowed ["notes", "7"] == [.get, .delete, .head]

/-! A path that only one row's pattern accepts lists only that row's method. -/

#guard Notes.allowed ["notes", "draft"] == [.get, .head]

/-! A path that no row accepts lists nothing, so its answer stays `404`. -/

#guard Notes.allowed ["notes", "7", "edit"] == []

#guard Notes.allowed ["notes", "-1"] == []

#guard Notes.allowed [] == []

/-! The `405` reply names the methods in its `Allow` header. -/

#guard
  (Reply.methodNotAllowed ((Notes.allowed ["notes"]).map toString)).headers ==
    [("allow", "GET, POST, HEAD")]

#guard (Reply.methodNotAllowed ["GET"]).status == 405

/-!
A path that ends in a slash after a segment answers no method, so `/notes/` gets `404` where
`/notes` answers. lean-routing's `matchTable` would accept it.
-/

#guard (matchTable Notes.routes .get ["notes", ""]).isSome

#guard (Notes.match? .get ["notes", ""]).isNone

#guard (Notes.match? .get ["notes"]).isSome

#guard Notes.allowed ["notes", ""] == []

#guard Notes.allowed ["notes", "7", ""] == []

#guard (Notes.reply? .delete ["notes", "7", ""]).isNone

#guard (Notes.reply? .delete ["notes", "7"]).isSome

/-! The root decodes to one empty segment, and it is not slashed. -/

def home (_ : Public) : Text :=
  "home"

api Root where
  GET "/" => home

#guard !slashed [""]

#guard !slashed []

#guard slashed ["", ""]

#guard !slashed ["notes", "", "7"]

#guard (Root.reply? .get [""]).isSome

#guard Root.allowed [""] == [.get, .head]

#guard Root.allowed ["", ""] == []

/-!
A `HEAD` request with no row of its own runs the `GET` row, and its reply has the same status and
headers and no body. A path with no `GET` row doesn't answer `HEAD`.
-/

def stamped (_ : Public) : Tagged Text :=
  ⟨⟨7⟩, "seven"⟩

def peek (_ : Public) : Text :=
  "peeked"

def keepNote (_ : Public) (note : Note) : Note :=
  note

api Heads where
  GET "/stamped" => stamped
  POST "/stamped" => addNote
  HEAD "/peek" => peek
  GET "/peek" => showDraft
  POST "/only" => keepNote

#guard (Heads.reply? .get ["stamped"]).map (·.body) == some "seven".toUTF8

#guard (Heads.reply? .head ["stamped"]).map (·.body) == some ByteArray.empty

#guard
  (Heads.reply? .head ["stamped"]).map
      (fun reply => (reply.status, reply.contentType, reply.headers)) ==
    (Heads.reply? .get ["stamped"]).map fun reply =>
      (reply.status, reply.contentType, reply.headers)

#guard ((Heads.reply? .get ["stamped"]).map (·.headers.length)).any (0 < ·)

#guard Heads.allowed ["stamped"] == [.get, .post, .head]

/-! A declared `HEAD` row answers before the `GET` row, and its reply has no body either. -/

#guard (Heads.route? .head ["peek"]).map (·.1.method) == some .head

#guard (Heads.route? .head ["stamped"]).map (·.1.method) == some .get

#guard (Heads.reply? .head ["peek"]).map (·.body) == some ByteArray.empty

#guard (Heads.reply? .get ["peek"]).map (·.body) == some "draft".toUTF8

#guard (Heads.reply? .head ["only"]).isNone

#guard Heads.allowed ["only"] == [.post]

#guard (Heads.reply? .head ["stamped", ""]).isNone

/-! Only `HEAD` falls back to the `GET` row. -/

#guard (Heads.reply? .options ["stamped"]).isNone

#guard (Heads.reply? .delete ["stamped"]).isNone

/-! A `HEAD` row's handler must leave the database as it was, as a `GET` row's must. -/

def touch (_ : Public) : Handler Text := do
  let _ ← statement ⟨"update notes set seen = true", #[]⟩
  return "touched"

/--
error: `ApiMethodTests.touch` answers a `GET` or `HEAD` request
-/
#guard_msgs (substring := true) in
api Touches where
  HEAD "/touch" => touch

end ApiMethodTests
