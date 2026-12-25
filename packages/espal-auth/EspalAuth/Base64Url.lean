/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

/-!
# Base64url

The base64 alphabet of RFC 4648 section 5, which is safe in a URL, without padding. A JSON Web
Token writes its three parts this way.

`decode?` reads only what `encode` writes. It refuses padding, a character outside the alphabet,
and a last character whose spare bits aren't zero. So each run of bytes has one spelling, which
`decode?_encode` and `encode_of_decode?` show. A check on the text of a token is then a check on
its bytes.
-/

@[expose] public section

namespace Espal.Base64Url

/-- The 64 characters, in the order of their values. -/
def alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

/-- The character for a value below 64. -/
def digit (value : Nat) : Char :=
  alphabet.getD value 'A'

/-- The value of a character of the alphabet. -/
def value? (c : Char) : Option Nat :=
  alphabet.idxOf? c

/-- `encode` over lists. Three bytes become four characters, and one or two bytes left over
become two or three. -/
def encodeList : List UInt8 → List Char
  | a :: b :: c :: rest =>
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    digit (n / 262144) ::
      digit (n / 4096 % 64) :: digit (n / 64 % 64) :: digit (n % 64) :: encodeList rest
  | [a, b] =>
    let n := a.toNat * 1024 + b.toNat * 4
    [digit (n / 4096), digit (n / 64 % 64), digit (n % 64)]
  | [a] =>
    let n := a.toNat * 16
    [digit (n / 64), digit (n % 64)]
  | [] => []

/-- `decode?` over lists. The spare bits of a last group must be zero. -/
def decodeList : List Char → Option (List UInt8)
  | w :: x :: y :: z :: rest => do
    let n := (← value? w) * 262144 + (← value? x) * 4096 + (← value? y) * 64 + (← value? z)
    let tail ← decodeList rest
    some (UInt8.ofNat (n / 65536) :: UInt8.ofNat (n / 256 % 256) :: UInt8.ofNat (n % 256) :: tail)
  | [w, x, y] => do
    let n := (← value? w) * 4096 + (← value? x) * 64 + (← value? y)
    if n % 4 = 0 then
      some [UInt8.ofNat (n / 1024), UInt8.ofNat (n / 4 % 256)]
    else
      none
  | [w, x] => do
    let n := (← value? w) * 64 + (← value? x)
    if n % 16 = 0 then
      some [UInt8.ofNat (n / 16)]
    else
      none
  | [_] => none
  | [] => some []

/-- The bytes as base64url text, without padding. -/
def encode (bytes : ByteArray) : String :=
  String.ofList (encodeList bytes.data.toList)

/-- The bytes that `text` spells, or `none` when `encode` writes no such text. -/
def decode? (text : String) : Option ByteArray :=
  (decodeList text.toList).map fun bytes => ⟨bytes.toArray⟩

theorem value?_digit (value : Nat) (small : value < 64) : value? (digit value) = some value := by
  have all : ∀ v : Fin 64, value? (digit v) = some v.val := by decide +kernel
  exact all ⟨value, small⟩

theorem digit_of_value? {c : Char} {value : Nat} (found : value? c = some value) :
    digit value = c ∧ value < 64 := by
  obtain ⟨small, at_, _⟩ := List.idxOf?_eq_some_iff.mp found
  exact ⟨by simp [digit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem small, at_], small⟩

/-- Four characters with known values decode to three bytes. `decodeList_encodeList` goes through
this lemma, since lean4lean reports deep recursion on a proof that unfolds `decodeList` on the
encoder's output. -/
theorem decodeList_four {w x y z : Char} {rest : List Char} {vw vx vy vz : Nat} {tail : List UInt8}
    (hw : value? w = some vw) (hx : value? x = some vx) (hy : value? y = some vy)
    (hz : value? z = some vz) (ht : decodeList rest = some tail) :
    decodeList (w :: x :: y :: z :: rest) =
      some
        (UInt8.ofNat ((vw * 262144 + vx * 4096 + vy * 64 + vz) / 65536) ::
          UInt8.ofNat ((vw * 262144 + vx * 4096 + vy * 64 + vz) / 256 % 256) ::
          UInt8.ofNat ((vw * 262144 + vx * 4096 + vy * 64 + vz) % 256) :: tail) := by
  simp [decodeList, hw, hx, hy, hz, ht]

theorem decodeList_encodeList (bytes : List UInt8) :
    decodeList (encodeList bytes) = some bytes := by
  induction bytes using encodeList.induct with
  | case1 a b c rest ih =>
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    simp only [encodeList]
    rw [decodeList_four (value?_digit _ (by omega)) (value?_digit _ (by omega))
        (value?_digit _ (by omega)) (value?_digit _ (by omega)) ih]
    have e1 :
      ∀ n,
        n = a.toNat * 65536 + b.toNat * 256 + c.toNat →
          n / 262144 * 262144 + n / 4096 % 64 * 4096 + n / 64 % 64 * 64 + n % 64 = n := by
      omega
    rw [e1 _ rfl]
    have e2 : (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 65536 = a.toNat := by omega
    have e3 : (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 256 % 256 = b.toNat := by omega
    have e4 : (a.toNat * 65536 + b.toNat * 256 + c.toNat) % 256 = c.toNat := by omega
    simp [e2, e3, e4]
  | case2 a b =>
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    simp only [encodeList, decodeList, bind, Option.bind]
    rw [value?_digit _ (by omega), value?_digit _ (by omega), value?_digit _ (by omega)]
    have e1 :
      ∀ n, n = a.toNat * 1024 + b.toNat * 4 → n / 4096 * 4096 + n / 64 % 64 * 64 + n % 64 = n := by
      omega
    simp only [e1 _ rfl]
    have e0 : (a.toNat * 1024 + b.toNat * 4) % 4 = 0 := by omega
    have e2 : (a.toNat * 1024 + b.toNat * 4) / 1024 = a.toNat := by omega
    have e3 : (a.toNat * 1024 + b.toNat * 4) / 4 % 256 = b.toNat := by omega
    simp [e0, e2, e3]
  | case3 a =>
    have ha := a.toNat_lt
    simp only [encodeList, decodeList, bind, Option.bind]
    rw [value?_digit _ (by omega), value?_digit _ (by omega)]
    have e1 : ∀ n, n = a.toNat * 16 → n / 64 * 64 + n % 64 = n := by omega
    simp only [e1 _ rfl]
    have e0 : a.toNat * 16 % 16 = 0 := by omega
    have e2 : a.toNat * 16 / 16 = a.toNat := by omega
    simp [e0, e2]
  | case4 => rfl

theorem encodeList_of_decodeList {text : List Char} {bytes : List UInt8}
    (decoded : decodeList text = some bytes) : encodeList bytes = text := by
  have m : ∀ k : Nat, (UInt8.ofNat k).toNat = k % 256 := fun k => by simp
  induction text using decodeList.induct generalizing bytes with
  | case1 w x y z rest
    ih =>
    simp only [decodeList, bind, Option.bind_eq_some_iff, Option.some.injEq] at decoded
    obtain ⟨vw, hw, vx, hx, vy, hy, vz, hz, tail, htail, rfl⟩ := decoded
    obtain ⟨rfl, lw⟩ := digit_of_value? hw
    obtain ⟨rfl, lx⟩ := digit_of_value? hx
    obtain ⟨rfl, ly⟩ := digit_of_value? hy
    obtain ⟨rfl, lz⟩ := digit_of_value? hz
    simp only [encodeList, m, ih htail]
    refine
        congr (congrArg _ (congrArg digit ?_))
          (congr (congrArg _ (congrArg digit ?_))
            (congr (congrArg _ (congrArg digit ?_))
              (congr (congrArg _ (congrArg digit ?_)) rfl))) <;>
      omega
  | case2 w x y =>
    simp only [decodeList, bind, Option.bind_eq_some_iff] at decoded
    obtain ⟨vw, hw, vx, hx, vy, hy, rest⟩ := decoded
    obtain ⟨rfl, lw⟩ := digit_of_value? hw
    obtain ⟨rfl, lx⟩ := digit_of_value? hx
    obtain ⟨rfl, ly⟩ := digit_of_value? hy
    split at rest
    · rename_i spare
      simp only [Option.some.injEq] at rest
      subst rest
      simp only [encodeList, m]
      have back :
        (vw * 4096 + vx * 64 + vy) / 1024 % 256 * 1024 +
            (vw * 4096 + vx * 64 + vy) / 4 % 256 % 256 * 4 =
          vw * 4096 + vx * 64 + vy := by
        omega
      rw [back]
      have e1 : (vw * 4096 + vx * 64 + vy) / 4096 = vw := by omega
      have e2 : (vw * 4096 + vx * 64 + vy) / 64 % 64 = vx := by omega
      have e3 : (vw * 4096 + vx * 64 + vy) % 64 = vy := by omega
      rw [e1, e2, e3]
    · cases rest
  | case3 w x =>
    simp only [decodeList, bind, Option.bind_eq_some_iff] at decoded
    obtain ⟨vw, hw, vx, hx, rest⟩ := decoded
    obtain ⟨rfl, lw⟩ := digit_of_value? hw
    obtain ⟨rfl, lx⟩ := digit_of_value? hx
    split at rest
    · simp only [Option.some.injEq] at rest
      subst rest
      simp only [encodeList, m]
      have e1 : (vw * 64 + vx) / 16 % 256 * 16 / 64 = vw := by omega
      have e2 : (vw * 64 + vx) / 16 % 256 * 16 % 64 = vx := by omega
      rw [e1, e2]
    · cases rest
  | case4 w => simp [decodeList] at decoded
  | case5 =>
    simp only [decodeList, Option.some.injEq] at decoded
    subst decoded
    rfl

/-- `decode?` reads back what `encode` writes. -/
theorem decode?_encode (bytes : ByteArray) : decode? (encode bytes) = some bytes := by
  simp [decode?, encode, decodeList_encodeList]

/-- Text that decodes is the text `encode` writes for those bytes, so bytes have one spelling. -/
theorem encode_of_decode? {text : String} {bytes : ByteArray}
    (decoded : decode? text = some bytes) : encode bytes = text := by
  simp only [decode?, Option.map_eq_some_iff] at decoded
  obtain ⟨list, found, rfl⟩ := decoded
  simp [encode, encodeList_of_decodeList found]

/-- Text without a `.`, then a `.`, splits at that `.`. -/
theorem split_dot (payload mac : List Char) (plain : ∀ c ∈ payload, c ≠ '.') :
    (payload ++ '.' :: mac).takeWhile (· != '.') = payload ∧
      (payload ++ '.' :: mac).dropWhile (· != '.') = '.' :: mac := by
  induction payload with
  | nil => simp
  | cons c payload
    ih =>
    have hc : (c != '.') = true := by simpa using plain c (by simp)
    have ih := ih fun d hd => plain d (by simp [hd])
    simp [hc, ih.1, ih.2]

/-- Every digit is in the alphabet. -/
theorem digit_mem (value : Nat) : digit value ∈ alphabet := by
  unfold digit
  rw [List.getD_eq_getElem?_getD]
  cases h : alphabet[value]? with
  | none => decide
  | some c => exact List.mem_of_getElem? h

/-- Base64url text holds no `.`, so a `.` can join two parts. -/
theorem encodeList_plain (bytes : List UInt8) : ∀ c ∈ encodeList bytes, c ≠ '.' := by
  have dot : '.' ∉ alphabet := by decide
  have each : ∀ value, digit value ≠ '.' := fun value same => dot (same ▸ digit_mem value)
  induction bytes using encodeList.induct with
  | case1 a b c rest ih =>
    intro d hd
    simp only [encodeList, List.mem_cons] at hd
    rcases hd with rfl | rfl | rfl | rfl | hd
    · exact each _
    · exact each _
    · exact each _
    · exact each _
    · exact ih d hd
  | case2 a b =>
    intro d hd
    simp only [encodeList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact each _
  | case3 a =>
    intro d hd
    simp only [encodeList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact each _
  | case4 => simp [encodeList]

end Espal.Base64Url
