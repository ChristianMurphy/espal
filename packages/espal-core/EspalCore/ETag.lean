/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Reply

/-!
# Entity tags and `If-Match`

An `ETag` names the version of a row, and prints as that version in quotes, such as `"7"`. A
response sends it in the `ETag` header through `Tagged`. A client that updates the row sends the
tag back in `If-Match`, and a handler reads it by taking an argument of type `IfMatch`.

The check itself belongs in the statement that writes, so that no other write can come between
the two. A handler passes `IfMatch.param` as one parameter and writes

```sql
update notes set text = $1, version = version + 1
where id = $2 and ($3 = '*' or version = any(nullif($3, '*')::bigint[]))
returning version
```

A statement that returns no row found no such row at an allowed version, and the handler answers
with `PreconditionFailed`, which is `412`. RFC 9110 gives that answer for a stale tag and for a
missing row alike.

`If-Match` compares tags character by character (RFC 9110, section 8.8.3.2). A weak tag, a tag
that isn't a version, and a version with leading zeros are well formed and match nothing. A tag
has one spelling, which `ETag.parse?_toString` and `ETag.toString_of_parse?` show.

`EspalCore.IfNoneMatch` covers `If-None-Match`, which answers `304` to a read and guards a write
to an absent row.
-/

@[expose] public section

namespace Espal

/-- A strong entity tag that names a row's version. -/
structure ETag where
  /-- The row's version. -/
  version : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The tag as its header value, which is the version in quotes. -/
def ETag.toString (tag : ETag) : String :=
  String.ofList ('"' :: (ToString.toString tag.version).toList ++ ['"'])

instance : ToString ETag :=
  ⟨ETag.toString⟩

/-- The tag that `text` spells. Only the exact text that `toString` prints spells one, so a
version with leading zeros or a weak tag gives `none`. -/
def ETag.parse? (text : String) : Option ETag :=
  match text.toList with
  | '"' :: rest =>
    match natOfDigits? (String.ofList rest.dropLast) with
    | some version => if (ETag.mk version).toString = text then some ⟨version⟩ else none
    | none => none
  | _ => none

/-- `parse?` reads back every tag that `toString` prints. -/
theorem ETag.parse?_toString (tag : ETag) : ETag.parse? tag.toString = some tag := by
  have h : natOfDigits? (String.ofList (Nat.toDigits 10 tag.version)) = some tag.version := by
    rw [← Nat.toList_repr, String.ofList_toList, ← Nat.toString_eq_repr]
    exact natOfDigits?_toString tag.version
  simp [ETag.parse?, ETag.toString, h]

/-- The only text that spells a tag is the one `toString` prints for it. -/
theorem ETag.toString_of_parse? (text : String) (tag : ETag) (h : ETag.parse? text = some tag) :
    tag.toString = text := by
  simp only [ETag.parse?] at h
  split at h
  · split at h
    · split at h
      · cases h
        assumption
      · cases h
    · cases h
  · cases h

/-- What an `If-Match` header allows. -/
inductive IfMatch where
  /-- `*`, which allows any version of a row that exists. -/
  | any
  /-- A list of tags, which allows these versions. -/
  | versions (allowed : List Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether the header allows a write to a row at `version`. -/
def IfMatch.admits : IfMatch → Nat → Bool
  | .any, _ => true
  | .versions allowed, version => allowed.contains version

theorem IfMatch.admits_versions (allowed : List Nat) (version : Nat) :
    (IfMatch.versions allowed).admits version = allowed.contains version :=
  rfl

/-- The header as one SQL parameter. It is `*`, or the allowed versions as a Postgres array
literal such as `{1,2}`. The module docstring shows the `where` clause that reads it. -/
def IfMatch.param : IfMatch → String
  | .any => "*"
  | .versions allowed => "{" ++ ",".intercalate (allowed.map toString) ++ "}"

namespace IfMatch

/-- Whether `c` may appear inside an entity tag's quotes (`etagc` in RFC 9110). -/
def tagChar (c : Char) : Bool :=
  c == '!' || (0x23 ≤ c.toNat && c.toNat ≤ 0x7E) || 0x80 ≤ c.toNat

/-- Where the scanner is in a list of entity tags. -/
inductive Scan where
  /-- Between tags. A tag may begin only when `open` holds, at the start or after a comma. -/
  | between («open» : Bool)
  /-- After the `W` of a weak tag. -/
  | weakW
  /-- After the `W/` of a weak tag. -/
  | weakSlash
  /-- Inside a tag's quotes, with its characters so far in reverse. -/
  | inside (weak : Bool) (text : List Char)

/-- Reads a list of entity tags (`#entity-tag` in RFC 9110), and gives each tag's text and whether
it is weak. Spaces and tabs may surround a comma, and an element between two commas may be empty.
Text that isn't such a list gives `none`. -/
def scan : Scan → List Char → List (Bool × String) → Option (List (Bool × String))
  | .between _, [], tags => some tags.reverse
  | .between «open», ' ' :: rest, tags => scan (.between «open») rest tags
  | .between «open», '\t' :: rest, tags => scan (.between «open») rest tags
  | .between _, ',' :: rest, tags => scan (.between true) rest tags
  | .between true, '"' :: rest, tags => scan (.inside false []) rest tags
  | .between true, 'W' :: rest, tags => scan .weakW rest tags
  | .weakW, '/' :: rest, tags => scan .weakSlash rest tags
  | .weakSlash, '"' :: rest, tags => scan (.inside true []) rest tags
  | .inside weak text, c :: rest, tags =>
    if c == '"' then scan (.between false) rest ((weak, String.ofList text.reverse) :: tags)
    else if tagChar c then scan (.inside weak (c :: text)) rest tags else none
  | _, _, _ => none

/-- The version that a scanned tag names, if it is a strong tag that spells one. -/
def versionOf? (tag : Bool × String) : Option Nat :=
  if tag.1 then none
  else (ETag.parse? (String.ofList ('"' :: tag.2.toList ++ ['"']))).map (·.version)

/-- Inside a tag's quotes, the scanner takes tag characters up to the closing quote. -/
theorem scan_inside (weak : Bool) (text cs rest : List Char) (tags : List (Bool × String))
    (h : ∀ c ∈ cs, tagChar c = true ∧ c ≠ '"') :
    scan (.inside weak text) (cs ++ '"' :: rest) tags =
      scan (.between false) rest ((weak, String.ofList (text.reverse ++ cs)) :: tags) := by
  induction cs generalizing text with
  | nil => simp [scan]
  | cons c cs ih =>
    have hc := h c (by simp)
    simp only [List.cons_append, scan, beq_iff_eq, hc.2, ite_false, hc.1, ite_true]
    rw [ih _ fun d hd => h d (by simp [hd])]
    simp

/-- Every digit of a printed number may appear inside a tag's quotes. -/
theorem tagChar_digits (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, tagChar c = true ∧ c ≠ '"' := by
  intro c hc
  have hd : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  refine ⟨?_, fun e => absurd (e ▸ hd) (by decide)⟩
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hd
  have : c.toNat = c.val.toNat := rfl
  have : '0'.val.toNat = 48 := rfl
  have : '9'.val.toNat = 57 := rfl
  simp only [tagChar, Char.isValue, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

end IfMatch

/-- What the `If-Match` value `value` allows. `*` alone allows any version, with spaces around
it ignored. A list of tags allows the versions its strong tags spell. A value that is neither, or
a list with no tag, gives `none`. -/
def IfMatch.parse? (value : String) : Option IfMatch :=
  if value.toList.filter (fun c => c != ' ' && c != '\t') == ['*'] then some .any
  else
    match IfMatch.scan (.between true) value.toList [] with
    | some [] => none
    | some tags => some (.versions (tags.filterMap IfMatch.versionOf?))
    | none => none

/-- A request that sends back one tag is allowed for that tag's version and no other. -/
theorem IfMatch.parse?_toString (tag : ETag) :
    IfMatch.parse? tag.toString = some (.versions [tag.version]) := by
  have hscan :
    IfMatch.scan (.between true) ('"' :: (Nat.toDigits 10 tag.version ++ ['"'])) [] =
      some [(false, String.ofList (Nat.toDigits 10 tag.version))] := by
    rw [IfMatch.scan, IfMatch.scan_inside _ _ _ _ _ (IfMatch.tagChar_digits tag.version)]
    simp [IfMatch.scan]
  have hversion :
    IfMatch.versionOf? (false, String.ofList (Nat.toDigits 10 tag.version)) = some tag.version := by
    simpa [IfMatch.versionOf?, ETag.toString] using
      congrArg (Option.map (·.version)) (ETag.parse?_toString tag)
  simp [IfMatch.parse?, ETag.toString, hscan, hversion]

/-- The `428` reply for a request that must state a precondition and doesn't, as an RFC 9457
problem. -/
def Reply.preconditionRequired : Reply :=
  ⟨428, "application/problem+json",
    "{\"type\":\"/problems/precondition-required\",\"title\":\"The request needs an If-Match header\",\"status\":428}".toUTF8,
    []⟩

/-- What a request's `If-Match` header lines allow. Several lines are read as one list, as
RFC 9110 defines them. A request with no line gets `428`, and one whose value isn't `*` or a
list of tags gets the `400` problem. -/
def IfMatch.ofHeader (values : List String) : Except Reply IfMatch :=
  match values with
  | [] => .error .preconditionRequired
  | _ =>
    match IfMatch.parse? (", ".intercalate values) with
    | some allowed => .ok allowed
    | none => .error (.badHeader "if-match" "The value must be * or a list of entity tags.")

/-- Reads the request's `If-Match` header and answers with `next`'s reply. A request that
`IfMatch.ofHeader` refuses gets its reply, and `next` doesn't run. -/
def withIfMatch (head : Head) (next : IfMatch → Eff Reply) : Eff Reply :=
  match IfMatch.ofHeader head.ifMatch with
  | .ok allowed => next allowed
  | .error reply => pure reply

theorem withIfMatch_ok (head : Head) (next : IfMatch → Eff Reply) (allowed : IfMatch)
    (h : IfMatch.ofHeader head.ifMatch = .ok allowed) : withIfMatch head next = next allowed := by
  simp [withIfMatch, h]

theorem withIfMatch_error (head : Head) (next : IfMatch → Eff Reply) (reply : Reply)
    (h : IfMatch.ofHeader head.ifMatch = .error reply) : withIfMatch head next = pure reply := by
  simp [withIfMatch, h]

/-- A value sent with the tag of its version. -/
structure Tagged (α : Type) where
  /-- The tag, sent in the `ETag` header. -/
  tag : ETag
  /-- The value whose reply gives the status, the body and its content type. -/
  value : α

/-- `Tagged` answers with the value's own reply and the tag in `ETag`. -/
instance {α : Type} [ToReply α] : ToReply (Tagged α) :=
  ⟨fun tagged =>
    let reply := toReply tagged.value
    { reply with headers := ("etag", tagged.tag.toString) :: reply.headers }⟩

/-- The error of a write whose `If-Match` allowed no current version of the row. -/
structure PreconditionFailed where
  deriving Inhabited, BEq, DecidableEq, Repr

/-- `PreconditionFailed` answers `412` as an RFC 9457 problem. -/
instance : ToReply PreconditionFailed :=
  ⟨fun _ =>
    ⟨412, "application/problem+json",
      "{\"type\":\"/problems/precondition-failed\",\"title\":\"The resource changed since it was read\",\"status\":412}".toUTF8,
      []⟩⟩

end Espal
