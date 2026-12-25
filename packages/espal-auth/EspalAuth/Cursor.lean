/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalAuth.Base64Url
public import EspalAuth.Mac
public import EspalCore.Paging

/-!
# Signed pagination cursors

A cursor says where the next page of a list starts. `Cursor.sign` writes one, and `Cursor.verify`
reads one against the request's `Cursor.Scope` and the time in seconds.

A cursor is its expiry and position in base64url, a `.`, and a MAC in base64url. The MAC covers
`Cursor.message`, which is the scope, the expiry and the position. The server builds the scope
from each request and never reads it from the cursor. So a cursor sent with other filters, to
another collection or for another tenant has the wrong MAC.

`Cursor.message_injective` shows that two different scopes, expiries or positions never give the
MAC the same input. `Cursor.mac_of_verify` shows that an accepted cursor is one that `sign` writes
for this scope under a listed key, and that it hasn't expired. `Cursor.verify_sign` shows that
`verify` reads back what `sign` writes.

`Pager.ofKeys` is the `Pager` a server passes to `serve`. It signs with its first key and accepts
a cursor that any of its keys signed.

A cursor is signed and not encrypted, so a client can read the position. No theorem says that a MAC
is hard to forge.
-/

@[expose] public section

namespace Espal.Cursor

/-- `bytes` with an end mark. A `0` ends the frame, and a `0` or `1` inside is written as two
bytes that start with `1`, so no frame is the start of another. -/
def frame : List UInt8 → List UInt8
  | [] => [0]
  | byte :: rest =>
    if byte = 0 then 1 :: 1 :: frame rest
    else if byte = 1 then 1 :: 2 :: frame rest else byte :: frame rest

/-- A text's UTF-8 bytes in a frame. -/
def text (value : String) : List UInt8 :=
  frame value.toUTF8.data.toList

/-- The filters, each after a `1`, and a `0` at the end. -/
def filterBytes : List (String × String) → List UInt8
  | [] => [0]
  | (name, value) :: rest => 1 :: (text name ++ (text value ++ filterBytes rest))

/-- The path segments, each after a `1`, and a `0` at the end. -/
def segmentBytes : List String → List UInt8
  | [] => [0]
  | segment :: rest => 1 :: (text segment ++ segmentBytes rest)

/-- A tenant after a `1`, or a `0` for none. -/
def tenantBytes : Option Tenant → List UInt8
  | none => [0]
  | some tenant => 1 :: text tenant.id

/-- A scope as bytes. No scope's bytes are the start of another's. -/
def Scope.bytes (scope : Scope) : List UInt8 :=
  tenantBytes scope.tenant ++ (segmentBytes scope.collection ++ filterBytes scope.filters)

/-- The lowest `count` base-256 digits of `value`, the highest first. -/
def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | count + 1, value => digits count (value / 256) ++ [(value % 256).toUInt8]

/-- The number that base-256 digits spell, the highest first. -/
def numberOf (bytes : List UInt8) : Nat :=
  bytes.foldl (fun sum byte => sum * 256 + byte.toNat) 0

/-- The eight bytes of `expires`, the highest first. -/
def expiryBytes (expires : UInt64) : List UInt8 :=
  digits 8 expires.toNat

/-- The expiry that bytes spell, the highest first. -/
def expiryOf (bytes : List UInt8) : UInt64 :=
  UInt64.ofNat (numberOf bytes)

/-- The part of a cursor that the client holds in the clear, which is the expiry and the
position. -/
def payload (expires : UInt64) (position : ByteArray) : ByteArray :=
  ⟨(expiryBytes expires ++ position.data.toList).toArray⟩

/-- The bytes a cursor's MAC covers, which are the scope, the expiry and the position. -/
def message (scope : Scope) (expires : UInt64) (position : ByteArray) : ByteArray :=
  ⟨(scope.bytes ++ (expiryBytes expires ++ position.data.toList)).toArray⟩

/-- The cursor for `position` in `scope`, good until the second `expires`. -/
def sign (key : Mac.Key .cursor) (scope : Scope) (expires : UInt64) (position : ByteArray) :
    String :=
  Base64Url.encode (payload expires position) ++ "." ++
    Base64Url.encode (key.mac (message scope expires position))

/-- The position that the cursor `text` holds, when one of `keys` gives its MAC for `scope` and
the time `seconds` is before its expiry. -/
def verify (keys : List (Mac.Key .cursor)) (scope : Scope) (seconds : Nat) (text : String) :
    Except Refusal ByteArray :=
  match text.toList.dropWhile (· != '.') with
  | '.' :: mac =>
    match Base64Url.decode? (String.ofList (text.toList.takeWhile (· != '.'))),
      Base64Url.decode? (String.ofList mac) with
    | some held, some macBytes =>
      let bytes := held.data.toList
      if bytes.length < 8 then .error .malformed
      else
        let expires := expiryOf (bytes.take 8)
        let position : ByteArray := ⟨(bytes.drop 8).toArray⟩
        if keys.any fun key => sameBytes (key.mac (message scope expires position)) macBytes then
          if seconds < expires.toNat then .ok position else .error .expired
        else .error .forged
    | _, _ => .error .malformed
  | _ => .error .malformed

/-! ## Lemmas -/

/-- A frame, then anything, reads back as that frame's bytes and what follows. -/
theorem frame_append_inj {first second restFirst restSecond : List UInt8}
    (same : frame first ++ restFirst = frame second ++ restSecond) :
    first = second ∧ restFirst = restSecond := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => simpa [frame] using same
    | cons b
      second =>
      by_cases b0 : b = 0 <;> by_cases b1 : b = 1 <;> simp [frame, b0, b1] at same
      exact absurd same.1.symm b0
  | cons a first ih =>
    cases second with
    | nil => by_cases a0 : a = 0 <;> by_cases a1 : a = 1 <;> simp [frame, a0, a1] at same
    | cons b second =>
      by_cases a0 : a = 0 <;> by_cases a1 : a = 1 <;> by_cases b0 : b = 0 <;>
        by_cases b1 : b = 1 <;>
        simp [frame, a0, a1, b0, b1] at same <;>
        first
        | (obtain ⟨rfl, rfl⟩ := ih same; simp_all)
        | (obtain ⟨rfl, rfl⟩ := ih same.2; simp_all)
        | simp_all

theorem text_append_inj {first second : String} {restFirst restSecond : List UInt8}
    (same : text first ++ restFirst = text second ++ restSecond) :
    first = second ∧ restFirst = restSecond := by
  obtain ⟨bytes, rest⟩ := frame_append_inj same
  refine ⟨?_, rest⟩
  have : first.toUTF8 = second.toUTF8 := by
    cases h : first.toUTF8
    cases h' : second.toUTF8
    simp_all
  exact String.toByteArray_inj.mp this

theorem filterBytes_append_inj {first second : List (String × String)}
    {restFirst restSecond : List UInt8}
    (same : filterBytes first ++ restFirst = filterBytes second ++ restSecond) :
    first = second ∧ restFirst = restSecond := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => simpa [filterBytes] using same
    | cons pair second => simp [filterBytes] at same
  | cons pair first ih =>
    cases second with
    | nil => simp [filterBytes] at same
    | cons other
      second =>
      simp only [filterBytes, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at same
      obtain ⟨name, same⟩ := text_append_inj same
      obtain ⟨value, same⟩ := text_append_inj same
      obtain ⟨rest, tail⟩ := ih same
      exact ⟨by rw [Prod.ext name value, rest], tail⟩

theorem segmentBytes_append_inj {first second : List String} {restFirst restSecond : List UInt8}
    (same : segmentBytes first ++ restFirst = segmentBytes second ++ restSecond) :
    first = second ∧ restFirst = restSecond := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => simpa [segmentBytes] using same
    | cons segment second => simp [segmentBytes] at same
  | cons segment first ih =>
    cases second with
    | nil => simp [segmentBytes] at same
    | cons other
      second =>
      simp only [segmentBytes, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at same
      obtain ⟨head, same⟩ := text_append_inj same
      obtain ⟨rest, tail⟩ := ih same
      exact ⟨by rw [head, rest], tail⟩

theorem tenantBytes_append_inj {first second : Option Tenant} {restFirst restSecond : List UInt8}
    (same : tenantBytes first ++ restFirst = tenantBytes second ++ restSecond) :
    first = second ∧ restFirst = restSecond := by
  cases first <;> cases second <;>
    simp only [tenantBytes, List.cons_append, List.nil_append, List.cons.injEq] at same
  · exact ⟨rfl, same.2⟩
  · simp at same
  · simp at same
  · rename_i a b
    obtain ⟨id, rest⟩ := text_append_inj same.2
    refine ⟨?_, rest⟩
    cases a
    cases b
    simp_all

theorem numberOf_append (bytes : List UInt8) (byte : UInt8) :
    numberOf (bytes ++ [byte]) = numberOf bytes * 256 + byte.toNat := by simp [numberOf]

theorem length_digits (count value : Nat) : (digits count value).length = count := by
  induction count generalizing value with
  | zero => rfl
  | succ count ih => simp [digits, ih]

theorem numberOf_digits (count value : Nat) :
    numberOf (digits count value) = value % 256 ^ count := by
  induction count generalizing value with
  | zero => simp [digits, numberOf, Nat.mod_one]
  | succ count
    ih =>
    rw [digits, numberOf_append, ih, Nat.pow_succ, Nat.mul_comm (256 ^ count), Nat.mod_mul]
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega

/-- Induction on a list from its end. -/
theorem snoc_induction {motive : List UInt8 → Prop} (nil : motive [])
    (snoc : ∀ bytes byte, motive bytes → motive (bytes ++ [byte])) (bytes : List UInt8) :
    motive bytes := by
  have reversed : ∀ rev : List UInt8, motive rev.reverse := by
    intro rev
    induction rev with
    | nil => exact nil
    | cons byte rev ih => simpa using snoc _ byte ih
  simpa using reversed bytes.reverse

theorem numberOf_lt (bytes : List UInt8) : numberOf bytes < 256 ^ bytes.length := by
  induction bytes using snoc_induction with
  | nil => simp [numberOf]
  | snoc bytes byte ih =>
    have := byte.toNat_lt
    rw [numberOf_append, List.length_append, List.length_singleton, Nat.pow_succ]
    omega

theorem digits_numberOf (bytes : List UInt8) : digits bytes.length (numberOf bytes) = bytes := by
  induction bytes using snoc_induction with
  | nil => rfl
  | snoc bytes byte ih =>
    have := byte.toNat_lt
    rw [List.length_append, List.length_singleton, digits, numberOf_append]
    have low : (numberOf bytes * 256 + byte.toNat) % 256 = byte.toNat := by omega
    have high : (numberOf bytes * 256 + byte.toNat) / 256 = numberOf bytes := by omega
    rw [low, high, ih]
    simp

theorem expiryOf_expiryBytes (expires : UInt64) : expiryOf (expiryBytes expires) = expires := by
  have small := expires.toNat_lt
  rw [expiryOf, expiryBytes, numberOf_digits, Nat.mod_eq_of_lt (by omega)]
  simp

theorem expiryBytes_expiryOf (bytes : List UInt8) (eight : bytes.length = 8) :
    expiryBytes (expiryOf bytes) = bytes := by
  have small := numberOf_lt bytes
  rw [eight] at small
  rw [expiryBytes, expiryOf, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simpa [eight] using digits_numberOf bytes

theorem Scope.bytes_append_inj {first second : Scope} {restFirst restSecond : List UInt8}
    (same : first.bytes ++ restFirst = second.bytes ++ restSecond) :
    first = second ∧ restFirst = restSecond := by
  simp only [Scope.bytes, List.append_assoc] at same
  obtain ⟨tenant, same⟩ := tenantBytes_append_inj same
  obtain ⟨collection, same⟩ := segmentBytes_append_inj same
  obtain ⟨filters, rest⟩ := filterBytes_append_inj same
  cases first
  cases second
  simp_all

/-- The payload's bytes split into the expiry and the position. -/
theorem payload_split (expires : UInt64) (position : ByteArray) :
    (payload expires position).data.toList.length ≥ 8 ∧
      expiryOf ((payload expires position).data.toList.take 8) = expires ∧
      (⟨((payload expires position).data.toList.drop 8).toArray⟩ : ByteArray) = position := by
  have eight : (expiryBytes expires).length = 8 := length_digits 8 _
  simp only [payload, List.toList_toArray, List.length_append, eight]
  refine ⟨by omega, ?_, ?_⟩
  · rw [List.take_left' eight, expiryOf_expiryBytes]
  · rw [List.drop_left' eight]

/-! ## Statements -/

/-- Two different scopes, expiries or positions never give the MAC the same input. -/
theorem message_injective (first second : Scope) (early late : UInt64) (a b : ByteArray)
    (same : message first early a = message second late b) :
    first = second ∧ early = late ∧ a = b := by
  simp only [message, ByteArray.mk.injEq] at same
  have same := congrArg Array.toList same
  obtain ⟨scope, same⟩ := Scope.bytes_append_inj same
  have eight : (expiryBytes early).length = (expiryBytes late).length := by
    rw [expiryBytes, expiryBytes, length_digits, length_digits]
  obtain ⟨expiry, position⟩ := List.append_inj same eight
  refine ⟨scope, ?_, ?_⟩
  · rw [← expiryOf_expiryBytes early, expiry, expiryOf_expiryBytes]
  · cases a
    cases b
    simp_all

/-- `verify` accepts text whose parts are known. The parts are plain variables, and `verify_sign`
goes through this lemma, since lean4lean reports deep recursion on a proof that unfolds `verify`
on the text `sign` writes. -/
theorem verify_of_parts {keys : List (Mac.Key .cursor)} {scope : Scope} {seconds : Nat}
    {text : String} {mac : List Char} {held macBytes : ByteArray}
    (dropped : text.toList.dropWhile (· != '.') = '.' :: mac)
    (heldDecoded : Base64Url.decode? (String.ofList (text.toList.takeWhile (· != '.'))) = some held)
    (macDecoded : Base64Url.decode? (String.ofList mac) = some macBytes)
    (long : 8 ≤ held.data.toList.length)
    (signed :
      (keys.any fun key =>
          sameBytes
            (key.mac
              (message scope (expiryOf (held.data.toList.take 8))
                ⟨(held.data.toList.drop 8).toArray⟩))
            macBytes) =
        true)
    (live : seconds < (expiryOf (held.data.toList.take 8)).toNat) :
    verify keys scope seconds text = .ok ⟨(held.data.toList.drop 8).toArray⟩ := by
  unfold verify
  simp only [dropped, heldDecoded, macDecoded]
  have big : 8 ≤ held.size := by rwa [Array.length_toList] at long
  simp [big, signed, live]

/-- `verify` reads back what `sign` writes, for the same scope, with a key on the list and before
the cursor expires. -/
theorem verify_sign (keys : List (Mac.Key .cursor)) (key : Mac.Key .cursor) (scope : Scope)
    (expires : UInt64) (position : ByteArray) (seconds : Nat) (listed : key ∈ keys)
    (live : seconds < expires.toNat) :
    verify keys scope seconds (sign key scope expires position) = .ok position := by
  obtain ⟨long, expiry, rest⟩ := payload_split expires position
  have split :=
    Base64Url.split_dot _ (Base64Url.encode (key.mac (message scope expires position))).toList
      (Base64Url.encodeList_plain (payload expires position).data.toList)
  have text :
    (sign key scope expires position).toList =
      Base64Url.encodeList (payload expires position).data.toList ++
        '.' :: (Base64Url.encode (key.mac (message scope expires position))).toList := by
    simp [sign, Base64Url.encode]
  have accepted :=
    verify_of_parts (keys := keys) (scope := scope) (seconds := seconds) (text :=
      sign key scope expires position) (held := payload expires position) (macBytes :=
      key.mac (message scope expires position))
      (by
        rw [text]; exact split.2)
      (by
        rw [text, split.1]
        exact Base64Url.decode?_encode _)
      (by
        rw [String.ofList_toList]; exact Base64Url.decode?_encode _)
      long
      (by
        rw [expiry, rest]
        exact List.any_eq_true.mpr ⟨key, listed, by simp [sameBytes]⟩)
      (by
        rw [expiry]; exact live)
  rw [accepted, rest]

/-- An accepted cursor is one that `sign` writes for this scope and position under a listed key,
with an expiry after the time. -/
theorem mac_of_verify {keys : List (Mac.Key .cursor)} {scope : Scope} {seconds : Nat}
    {text : String} {position : ByteArray}
    (accepted : verify keys scope seconds text = .ok position) :
    ∃ key ∈ keys,
      ∃ expires : UInt64, seconds < expires.toNat ∧ text = sign key scope expires position := by
  unfold verify at accepted
  split at accepted
  · rename_i mac dropped
    split at accepted
    · rename_i held macBytes heldDecoded macDecoded
      simp only at accepted
      split at accepted
      · cases accepted
      · rename_i long
        split at accepted
        · rename_i signed
          split at accepted
          · rename_i live
            cases accepted
            obtain ⟨key, listed, same⟩ := List.any_eq_true.mp signed
            simp only [sameBytes, decide_eq_true_eq] at same
            refine ⟨key, listed, expiryOf (held.data.toList.take 8), live, ?_⟩
            have eight : (held.data.toList.take 8).length = 8 := by
              rw [List.length_take]
              omega
            have whole :
              payload (expiryOf (held.data.toList.take 8)) ⟨(held.data.toList.drop 8).toArray⟩ =
                held := by
              cases held
              simp [payload, expiryBytes_expiryOf _ eight]
            have joined :=
              (List.takeWhile_append_dropWhile (p := (· != '.')) (l := text.toList)).symm
            rw [dropped] at joined
            rw [sign, whole, same, Base64Url.encode_of_decode? heldDecoded,
              Base64Url.encode_of_decode? macDecoded]
            apply String.toList_inj.mp
            simpa using joined
          · cases accepted
        · cases accepted
    · cases accepted
  · cases accepted

end Espal.Cursor

namespace Espal

/-- The pager of a server that signs cursors with the first of `keys` and accepts one that any
of them signed. So a new key goes first, and an old one stays listed until its cursors expire. -/
def Pager.ofKeys (keys : List (Mac.Key .cursor)) : Pager where
  sign scope expires position :=
    match keys with
    | key :: _ => Cursor.sign key scope expires position
    | [] => ""
  verify := Cursor.verify keys

theorem Pager.verify_ofKeys (keys : List (Mac.Key .cursor)) :
    (Pager.ofKeys keys).verify = Cursor.verify keys :=
  rfl

theorem Pager.sign_ofKeys_cons (key : Mac.Key .cursor) (rest : List (Mac.Key .cursor)) :
    (Pager.ofKeys (key :: rest)).sign = Cursor.sign key :=
  rfl

/-- With at least one key, `Pager.ofKeys` reads back each cursor it writes. -/
theorem Pager.ofKeys_lawful (keys : List (Mac.Key .cursor)) (nonempty : keys ≠ []) :
    (Pager.ofKeys keys).Lawful := by
  match keys, nonempty with
  | key :: rest, _ =>
    intro scope expires position seconds live
    rw [Pager.verify_ofKeys, Pager.sign_ofKeys_cons]
    exact
      Cursor.verify_sign (key :: rest) key scope expires position seconds List.mem_cons_self live

end Espal
