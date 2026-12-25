/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Query
public import Routing.Handler
import all Std.Http.Data.URI.Encoding
import all Std.Http.Internal.Char

/-!
# Links as URLs

`Link.toString` writes a `Link` as the path and query of a URL, such as `/search?q=lean&page=2`.
Each path segment is percent-encoded as lean-routing encodes its own links.

A query key or value keeps only letters, digits, `-`, `.`, `_` and `~`, and every other byte is
percent-encoded. So a space is `%20` and `+` is `%2B`. A decoder that reads `+` as a space and
one that doesn't then read the same value.

`Link.toString_local` shows that the URL stays on its host. `Link.toString_plain` shows that it
holds no `>` and no line break, so it fits between the `<` and `>` of a `Link` header.

No theorem here says the server reads a written link back. That depends on `Std.Http`'s parser,
so a property test checks it on generated links.
-/

@[expose] public section

namespace Espal

open Std.Http

/-- Whether a query key or value keeps the byte `b` as it is. -/
def queryKeeps (b : UInt8) : Bool :=
  (b ≥ 0x41 && b ≤ 0x5a) || (b ≥ 0x61 && b ≤ 0x7a) || (b ≥ 0x30 && b ≤ 0x39) || b == 0x2d ||
    b == 0x2e ||
    b == 0x5f ||
    b == 0x7e

/-- The upper-case hexadecimal digit for `n`, which is below 16. -/
def hexUpper (n : UInt8) : Char :=
  Char.ofNat (if n < 10 then 0x30 + n.toNat else 0x41 + n.toNat - 10)

/-- A query key or value, with every byte that `queryKeeps` rejects percent-encoded. -/
def encodeQueryPart (s : String) : String :=
  s.toUTF8.foldl (init := "") fun acc b =>
    if queryKeeps b then acc.push (Char.ofNat b.toNat)
    else ((acc.push '%').push (hexUpper (b >>> 4))).push (hexUpper (b &&& 0xf))

/-- The path and query of the URL for `link`. An empty query writes no `?`. -/
protected def Link.toString (link : Link) : String :=
  let path := Routing.encodedPath (link.path.map fun s => toString (URI.EncodedSegment.encode s))
  if link.query.isEmpty then path
  else
    path ++ "?" ++
      "&".intercalate
        (link.query.map fun (key, value) => encodeQueryPart key ++ "=" ++ encodeQueryPart value)

instance : ToString Link :=
  ⟨Link.toString⟩

/-! ## Characters a link never holds -/

/-- The loop inside `ByteArray.foldl` keeps a property that each step keeps. -/
theorem foldlM_loop_invariant {β : Type} (P : β → Prop) (f : β → UInt8 → β) (as : ByteArray)
    (stop : Nat) (h : stop ≤ as.size) (step : ∀ acc b, P acc → P (f acc b)) (i j : Nat) (b : β)
    (hb : P b) :
    P
      (Id.run
        (ByteArray.foldlM.loop (m := Id) (fun acc byte => pure (f acc byte)) as stop h i j b)) := by
  induction i generalizing j b with
  | zero =>
    unfold ByteArray.foldlM.loop
    split <;> simpa using hb
  | succ i ih =>
    unfold ByteArray.foldlM.loop
    split
    · simpa using ih (j + 1) _ (step _ _ hb)
    · simpa using hb

/-- A property that holds at the start of a fold over bytes, and that each step keeps, holds at
its end. -/
theorem ByteArray.foldl_invariant {β : Type} (P : β → Prop) (f : β → UInt8 → β) (init : β)
    (as : ByteArray) (start : P init) (step : ∀ acc b, P acc → P (f acc b)) :
    P (as.foldl f init) := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, ↓reduceDIte]
  exact foldlM_loop_invariant P f as as.size (Nat.le_refl _) step _ _ _ start

/-- A byte that a query part keeps is none of the three characters. -/
theorem plain_kept (b : UInt8) (kept : queryKeeps b = true) :
    Char.ofNat b.toNat ≠ '>' ∧ Char.ofNat b.toNat ≠ '\r' ∧ Char.ofNat b.toNat ≠ '\n' := by
  have all :
    ∀ n,
      n < 256 →
        queryKeeps (UInt8.ofNat n) = true →
        Char.ofNat n ≠ '>' ∧ Char.ofNat n ≠ '\r' ∧ Char.ofNat n ≠ '\n' := by
    decide +kernel
  simpa using all b.toNat b.toNat_lt (by simpa using kept)

/-- A hexadecimal digit is none of the three characters. -/
theorem plain_hex (n : UInt8) : hexUpper n ≠ '>' ∧ hexUpper n ≠ '\r' ∧ hexUpper n ≠ '\n' := by
  have all :
    ∀ k,
      k < 256 →
        hexUpper (UInt8.ofNat k) ≠ '>' ∧
          hexUpper (UInt8.ofNat k) ≠ '\r' ∧ hexUpper (UInt8.ofNat k) ≠ '\n' := by
    decide +kernel
  simpa using all n.toNat n.toNat_lt

/-- An encoded query part holds none of the three characters. -/
theorem plain_encodeQueryPart (s : String) :
    ∀ c ∈ (encodeQueryPart s).toList, c ≠ '>' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  unfold encodeQueryPart
  refine
    ByteArray.foldl_invariant (β := String)
      (fun acc : String => ∀ c ∈ acc.toList, c ≠ '>' ∧ c ≠ '\r' ∧ c ≠ '\n') _ _ _ ?_ ?_
  · simp
  · intro acc b ih c hc
    split at hc
    · rename_i kept
      simp only [String.toList_push, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact ih c hc
      · exact plain_kept b kept
    · simp only [String.toList_push, List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | rfl) | rfl) | rfl
      · exact ih c hc
      · decide
      · exact plain_hex _
      · exact plain_hex _

/-- A one-byte character in a list has its byte among the list's UTF-8 bytes. -/
theorem mem_utf8Encode_of_mem {l : List Char} {c : Char} (found : c ∈ l) (one : c.utf8Size = 1) :
    c.val.toUInt8 ∈ l.utf8Encode.data := by
  induction l with
  | nil => simp at found
  | cons d l ih =>
    rw [List.utf8Encode_cons]
    rcases List.mem_cons.mp found with rfl | found
    · simp [List.utf8Encode, String.utf8EncodeChar_eq_singleton one]
    · simpa using Or.inr (ih found)

/-- An encoded string holds no one-byte character that its rule and the encoder leave out. -/
theorem not_mem_toList_encodedString {r : UInt8 → Bool} (encoded : URI.EncodedString r) (c : Char)
    (one : c.utf8Size = 1) (out : URI.isEncodedChar r c.val.toUInt8 = false) :
    c ∉ (toString encoded).toList := by
  intro found
  have bytes : (toString encoded).toList.utf8Encode = encoded.toByteArray :=
    String.utf8Encode_toList
  have byte := mem_utf8Encode_of_mem found one
  rw [bytes] at byte
  have allowed := Array.all_eq_true'.mp encoded.valid _ byte
  exact absurd allowed (by simpa using out)

/-- An encoded path segment holds none of the three characters. -/
theorem plain_segment (encoded : URI.EncodedSegment) :
    ∀ c ∈ (toString encoded).toList, c ≠ '>' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  intro c found
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
    exact not_mem_toList_encodedString encoded _ (by decide) (by decide +kernel) found

/-! ## A link stays on its host

A browser reads a `Location` that starts with `//` or `/\` as another host. A link's URL starts
with one `/` and never with two, so a redirect to a link stays on the site. -/

/-- An encoded string never starts with a one-byte character its rule and the encoder leave out. -/
theorem head?_toList_encodedString_ne {r : UInt8 → Bool} (encoded : URI.EncodedString r) (c : Char)
    (hsize : c.utf8Size = 1) (hc : URI.isEncodedChar r c.val.toUInt8 = false) :
    (toString encoded).toList.head? ≠ some c := fun h =>
  not_mem_toList_encodedString encoded c hsize hc (List.mem_of_mem_head? h)

/-- A path whose parts start with neither `/` nor `\` starts with exactly one `/`. -/
theorem toList_encodedPath (parts : List String)
    (h : ∀ p ∈ parts, p.toList.head? ≠ some '/' ∧ p.toList.head? ≠ some '\\') :
    ∃ rest,
      (Routing.encodedPath parts).toList = '/' :: rest ∧
        rest.head? ≠ some '/' ∧ rest.head? ≠ some '\\' := by
  unfold Routing.encodedPath
  split
  · exact
      ⟨_, by
        simp [String.toList_append]; rfl, by simp, by simp⟩
  · rename_i hne
    cases parts with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons p
      ps =>
      refine ⟨("/".intercalate (p :: ps)).toList, by simp [String.toList_append], ?_⟩
      have hp := h p (by simp)
      cases hpl : p.toList with
      | nil =>
        have : p = "" := by simpa using hpl
        subst this
        cases ps with
        | nil => simp
        | cons q qs => exact absurd rfl (hne q qs)
      | cons c cs =>
        rw [hpl] at hp
        have : ("/".intercalate (p :: ps)).toList.head? = some c := by
          cases ps with
          | nil => simp [hpl]
          | cons q qs => simp [String.toList_intercalate, hpl, List.intercalate]
        rw [this]
        simpa using hp

/-- The URL of a link starts with `/`, and its second character is neither `/` nor `\`. A browser
that follows it stays on the same host. -/
theorem Link.toString_local (link : Link) :
    link.toString.toList.head? = some '/' ∧
      link.toString.toList[1]? ≠ some '/' ∧ link.toString.toList[1]? ≠ some '\\' := by
  obtain ⟨rest, hpath, hslash, hback⟩ :=
    toList_encodedPath (link.path.map fun s => toString (URI.EncodedSegment.encode s))
      (by
        intro p hp
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
        exact
          ⟨head?_toList_encodedString_ne _ '/' (by decide) (by decide +kernel),
            head?_toList_encodedString_ne _ '\\' (by decide) (by decide +kernel)⟩)
  unfold Link.toString
  simp only []
  split
  · rw [hpath]
    cases rest <;> simp_all
  · simp only [String.toList_append, hpath]
    cases rest <;> simp_all

/-! ## A link fits inside a `Link` header

A `Link` header writes a URL between `<` and `>`. A link's URL holds no `>` and no line break, so
it can't end that part early or start another header. -/

/-- Joining strings adds only the separator's characters. -/
theorem mem_toList_intercalate {sep : String} {parts : List String} {c : Char}
    (found : c ∈ (sep.intercalate parts).toList) : c ∈ sep.toList ∨ ∃ p ∈ parts, c ∈ p.toList := by
  rw [String.toList_intercalate] at found
  induction parts with
  | nil => simp [List.intercalate] at found
  | cons p ps ih =>
    cases ps with
    | nil => exact .inr ⟨p, by simp, by simpa [List.intercalate] using found⟩
    | cons q
      qs =>
      have split :
        c ∈ p.toList ∨
          c ∈ sep.toList ∨ c ∈ sep.toList.intercalate ((q :: qs).map String.toList) := by
        simpa [List.intercalate, List.intersperse, or_assoc] using found
      rcases split with here | here | later
      · exact .inr ⟨p, by simp, here⟩
      · exact .inl here
      · rcases ih later with h | ⟨r, hr, h⟩
        · exact .inl h
        · exact .inr ⟨r, List.mem_cons_of_mem _ hr, h⟩

/-- The URL of a link holds no `>`, carriage return or line feed. A `Link` header writes the URL
between `<` and `>`, so the URL can't end that part early or start another header. -/
theorem Link.toString_plain (link : Link) :
    ∀ c ∈ link.toString.toList, c ≠ '>' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  have path :
    ∀
      c ∈
        (Routing.encodedPath
            (link.path.map fun s => toString (URI.EncodedSegment.encode s))).toList,
      c ≠ '>' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
    intro c found
    have joined :
      c ∈ "/./".toList ∨
        c ∈ "/".toList ∨
        ∃ p ∈ link.path.map (fun s => toString (URI.EncodedSegment.encode s)), c ∈ p.toList := by
      unfold Routing.encodedPath at found
      split at found <;> simp only [String.toList_append, List.mem_append] at found
      · exact found.elim .inl fun h => .inr (mem_toList_intercalate h)
      · exact found.elim (fun h => .inr (.inl h)) fun h => .inr (mem_toList_intercalate h)
    rcases joined with h | h | ⟨p, hp, h⟩
    · have : c = '/' ∨ c = '.' ∨ c = '/' := by simpa using h
      rcases this with rfl | rfl | rfl <;> decide
    · have : c = '/' := by simpa using h
      subst this; decide
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
      exact plain_segment _ c h
  intro c found
  unfold Link.toString at found
  simp only [] at found
  split at found
  · exact path c found
  · simp only [String.toList_append, List.mem_append] at found
    rcases found with (found | found) | found
    · exact path c found
    · have : c = '?' := by simpa using found
      subst this; decide
    · rcases mem_toList_intercalate found with h | ⟨p, hp, h⟩
      · have : c = '&' := by simpa using h
        subst this; decide
      · obtain ⟨⟨key, value⟩, _, rfl⟩ := List.mem_map.mp hp
        simp only [String.toList_append, List.mem_append] at h
        rcases h with (h | h) | h
        · exact plain_encodeQueryPart key c h
        · have : c = '=' := by simpa using h
          subst this; decide
        · exact plain_encodeQueryPart value c h

end Espal
