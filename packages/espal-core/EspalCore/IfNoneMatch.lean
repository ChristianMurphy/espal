/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.ETag

/-!
# `If-None-Match`, `304` and writes to an absent row

A client that holds a row at some version sends its tag in `If-None-Match` on the next `GET`.
`Reply.conditional` answers `304` with the reply's headers and no body when the tag still names
the row's version. The `api` command passes every `GET` row's reply through it, so a handler
that returns a `Tagged` value needs no change. `Reply.conditional_tagged` says when a tagged
reply becomes a `304`.

The check acts on a `200` reply that carries an `ETag`, and leaves any other reply alone. A
request without the header gets the reply unchanged, and a value that isn't `*` or a list of tags
gets `400`.

`If-None-Match` compares tags weakly (RFC 9110, section 8.8.3.2), so `W/"7"` and `"7"` both name
version 7. A tag that isn't a version, and a version with leading zeros, match nothing.

On a write, `If-None-Match: *` asks for the write only when the row doesn't exist. A handler
takes an argument of type `IfAbsent`, which the header fills, and writes

```sql
insert into notes (id, text) values ($1, $2) on conflict (id) do nothing returning version
```

A statement that returns no row found the row present, and the handler answers with
`PreconditionFailed`, which is `412`. A write that lists tags gets `400`.
-/

@[expose] public section

universe u

namespace Espal

/-- What an `If-None-Match` header lists. -/
inductive IfNoneMatch where
  /-- `*`, which matches any version of a row that exists. -/
  | any
  /-- A list of tags, which matches these versions. -/
  | versions (listed : List Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether the header matches a row at `version`. -/
def IfNoneMatch.matches : IfNoneMatch → Nat → Bool
  | .any, _ => true
  | .versions listed, version => listed.contains version

/-- The version that a scanned tag names, weak or strong. -/
def IfNoneMatch.versionOf? (tag : Bool × String) : Option Nat :=
  (ETag.parse? (String.ofList ('"' :: tag.2.toList ++ ['"']))).map (·.version)

/-- What the `If-None-Match` value `value` lists. `*` alone lists every version, with spaces
around it ignored. A list of tags lists the versions its tags spell, weak or strong. A value that
is neither, or a list with no tag, gives `none`. -/
def IfNoneMatch.parse? (value : String) : Option IfNoneMatch :=
  if value.toList.filter (fun c => c != ' ' && c != '\t') == ['*'] then some .any
  else
    match IfMatch.scan (.between true) value.toList [] with
    | some [] => none
    | some tags => some (.versions (tags.filterMap IfNoneMatch.versionOf?))
    | none => none

/-- A tag of a printed number names that number, weak or strong. -/
theorem IfNoneMatch.versionOf?_digits (weak : Bool) (tag : ETag) :
    IfNoneMatch.versionOf? (weak, String.ofList (Nat.toDigits 10 tag.version)) =
      some tag.version := by
  simpa [IfNoneMatch.versionOf?, ETag.toString] using
    congrArg (Option.map (·.version)) (ETag.parse?_toString tag)

theorem IfNoneMatch.parse?_toString (tag : ETag) :
    IfNoneMatch.parse? tag.toString = some (.versions [tag.version]) := by
  have hscan :
    IfMatch.scan (.between true) ('"' :: (Nat.toDigits 10 tag.version ++ ['"'])) [] =
      some [(false, String.ofList (Nat.toDigits 10 tag.version))] := by
    rw [IfMatch.scan, IfMatch.scan_inside _ _ _ _ _ (IfMatch.tagChar_digits tag.version)]
    simp [IfMatch.scan]
  simp [IfNoneMatch.parse?, ETag.toString, hscan, IfNoneMatch.versionOf?_digits]

theorem IfNoneMatch.parse?_weak (tag : ETag) :
    IfNoneMatch.parse? ("W/" ++ tag.toString) = some (.versions [tag.version]) := by
  have hscan :
    IfMatch.scan (.between true) ('W' :: '/' :: '"' :: (Nat.toDigits 10 tag.version ++ ['"'])) [] =
      some [(true, String.ofList (Nat.toDigits 10 tag.version))] := by
    rw [IfMatch.scan, IfMatch.scan, IfMatch.scan,
      IfMatch.scan_inside _ _ _ _ _ (IfMatch.tagChar_digits tag.version)]
    simp [IfMatch.scan]
  simp [IfNoneMatch.parse?, ETag.toString, hscan, IfNoneMatch.versionOf?_digits]

/-- `reply` as a `304`, with its headers and no body. -/
def Reply.notModified (reply : Reply) : Reply :=
  { reply with
    status := 304, body := .empty }

/-- The version that the reply's `ETag` header names. -/
def Reply.version? (reply : Reply) : Option Nat :=
  ((reply.headers.lookup "etag").bind ETag.parse?).map (·.version)

/-- `reply` for a `GET` that sent the `If-None-Match` lines `values`. Only a `200` reply with an
`ETag` that names a version is checked. A match gives `304`, and lines that aren't `*` or a list
of tags give the `400` problem. Several lines are read as one list. -/
def Reply.conditional (values : List String) (reply : Reply) : Reply :=
  if reply.status ≠ 200 ∨ values = [] then reply
  else
    match reply.version? with
    | none => reply
    | some version =>
      match IfNoneMatch.parse? (", ".intercalate values) with
      | none => .badHeader "if-none-match" "The value must be * or a list of entity tags."
      | some seen => if seen.matches version then reply.notModified else reply

theorem Reply.conditional_nil (reply : Reply) : reply.conditional [] = reply := by
  simp [Reply.conditional]

theorem Reply.conditional_status (values : List String) (reply : Reply) (h : reply.status ≠ 200) :
    reply.conditional values = reply := by simp [Reply.conditional, h]

/-- A tagged reply's `ETag` header names its tag's version. -/
theorem Tagged.version? {α : Type} [ToReply α] (tagged : Tagged α) :
    (toReply tagged).version? = some tagged.tag.version := by
  simp [Reply.version?, toReply, ETag.parse?_toString]

theorem Reply.conditional_tagged {α : Type} [ToReply α] (values : List String) (tagged : Tagged α)
    (seen : IfNoneMatch) (ok : (toReply tagged.value).status = 200) (sent : values ≠ [])
    (h : IfNoneMatch.parse? (", ".intercalate values) = some seen) :
    (toReply tagged).conditional values =
      if seen.matches tagged.tag.version then (toReply tagged).notModified else toReply tagged := by
  have status : (toReply tagged).status = 200 := ok
  simp [Reply.conditional, status, sent, Tagged.version?, h]

theorem Reply.conditional_bad {α : Type} [ToReply α] (values : List String) (tagged : Tagged α)
    (ok : (toReply tagged.value).status = 200) (sent : values ≠ [])
    (h : IfNoneMatch.parse? (", ".intercalate values) = none) :
    (toReply tagged).conditional values =
      .badHeader "if-none-match" "The value must be * or a list of entity tags." := by
  have status : (toReply tagged).status = 200 := ok
  simp [Reply.conditional, status, sent, Tagged.version?, h]

/-- Marks a write that takes effect only when its row doesn't exist yet. -/
structure IfAbsent where
  deriving Inhabited, BEq, DecidableEq, Repr

/-- The `428` reply for a write that must send `If-None-Match` and doesn't, as an RFC 9457
problem. -/
def Reply.ifNoneMatchRequired : Reply :=
  ⟨428, "application/problem+json",
    "{\"type\":\"/problems/precondition-required\",\"title\":\"The request needs an If-None-Match header\",\"status\":428}".toUTF8,
    []⟩

/-- Whether a request's `If-None-Match` lines ask for a write only when the row is absent. A
request with no line gets `428`, and one whose value isn't `*` gets the `400` problem. -/
def IfAbsent.ofHeader (values : List String) : Except Reply IfAbsent :=
  match values with
  | [] => .error .ifNoneMatchRequired
  | _ =>
    match IfNoneMatch.parse? (", ".intercalate values) with
    | some .any => .ok ⟨⟩
    | _ => .error (.badHeader "if-none-match" "The value must be *.")

theorem IfAbsent.ofHeader_eq_ok (values : List String) (mark : IfAbsent) :
    IfAbsent.ofHeader values = .ok mark ↔
      values ≠ [] ∧ IfNoneMatch.parse? (", ".intercalate values) = some .any := by
  cases values with
  | nil => simp [IfAbsent.ofHeader]
  | cons value values =>
    simp only [IfAbsent.ofHeader]
    split <;> simp_all

/-- Reads the request's `If-None-Match` header and answers with `next`'s reply. A request that
`IfAbsent.ofHeader` refuses gets its reply, and `next` doesn't run. -/
def withIfAbsent (head : Head) (next : IfAbsent → Eff Reply) : Eff Reply :=
  match IfAbsent.ofHeader head.ifNoneMatch with
  | .ok mark => next mark
  | .error reply => pure reply

theorem withIfAbsent_ok (head : Head) (next : IfAbsent → Eff Reply) (mark : IfAbsent)
    (h : IfAbsent.ofHeader head.ifNoneMatch = .ok mark) : withIfAbsent head next = next mark := by
  simp [withIfAbsent, h]

theorem withIfAbsent_error (head : Head) (next : IfAbsent → Eff Reply) (reply : Reply)
    (h : IfAbsent.ofHeader head.ifNoneMatch = .error reply) :
    withIfAbsent head next = pure reply := by simp [withIfAbsent, h]

/-- `program`'s reply, checked against the request's `If-None-Match` header. A request without
the header runs `program` itself. -/
def withIfNoneMatch (head : Head) (program : Eff Reply) : Eff Reply :=
  match head.ifNoneMatch with
  | [] => program
  | values => (·.conditional values) <$> program

/-- The check changes the reply and nothing else in the world. -/
@[simp]
theorem Eff.eval_withIfNoneMatch (head : Head) (program : Eff Reply) (world : World) :
    (withIfNoneMatch head program).eval world =
      ((program.eval world).1.conditional head.ifNoneMatch, (program.eval world).2) := by
  unfold withIfNoneMatch
  split
  · next h => simp [h, Reply.conditional_nil]
  · simp [Eff.eval_map]

/-- The endpoint of a `GET` handler that takes no query parameter. Its reply is checked against
the request's `If-None-Match` header. -/
def Endpoint.ofRead {ρ : Type u} [ToAnswer ρ] (result : ρ) : Endpoint :=
  .noBody fun _ head => withIfNoneMatch head (ToAnswer.answer result)

end Espal
