module

import Espal

/-!
Tests for `espal-auth` that run OpenSSL, which `lake test` can't, since it checks at compile time
and the MAC is compiled C. `lake exe auth-test` checks `hmacSha384` against the test cases of
RFC 4231, `sameBytes` against Lean's own comparison, and `Jwt.verify` against tokens that PyJWT
2.15.0 and Python's `hmac` module made.
-/

open Espal

/-- Fails the run with `message` unless `ok`. -/
def check (message : String) (ok : Bool) : IO Unit :=
  unless ok do
    throw (IO.userError message)

/-- The bytes that a text of hex digits spells. -/
def unhex (text : String) : ByteArray :=
  let value (c : Char) : UInt8 := if c.isDigit then c.toNat.toUInt8 - 48 else c.toNat.toUInt8 - 87
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: rest, out => go rest (out.push (value a * 16 + value b))
    | _, out => out
  go text.toList .empty

/-- `count` copies of `byte`. -/
def filled (count : Nat) (byte : UInt8) : ByteArray :=
  ⟨Array.replicate count byte⟩

/-- RFC 4231 test cases 1 to 4, 6 and 7, as key, message and HMAC-SHA384. Case 5 truncates the
MAC, which Espal doesn't. -/
def vectors : List (ByteArray × ByteArray × String) :=
  [(filled 20 0x0b, "Hi There".toUTF8,
      "afd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59cfaea9ea9076ede7f4af152e8b2fa9cb6"),
    ("Jefe".toUTF8, "what do ya want for nothing?".toUTF8,
      "af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e8e2240ca5e69e2c78b3239ecfab21649"),
    (filled 20 0xaa, filled 50 0xdd,
      "88062608d3e6ad8a0aa2ace014c8a86f0aa635d947ac9febe83ef4e55966144b2a5ab39dc13814b94e3ab6e101a34f27"),
    (unhex "0102030405060708090a0b0c0d0e0f10111213141516171819", filled 50 0xcd,
      "3e8a69b7783c25851933ab6290af6ca77a9981480850009cc5577c6e1f573b4e6801dd23c4a7d679ccf8a386c674cffb"),
    (filled 131 0xaa, "Test Using Larger Than Block-Size Key - Hash Key First".toUTF8,
      "4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c60c2ef6ab4030fe8296248df163f44952"),
    (filled 131 0xaa,
      ("This is a test using a larger than block-size key and a larger than block-size data. " ++
          "The key needs to be hashed before being used by the HMAC algorithm.").toUTF8,
      "6617178e941f020d351e2f254e8fd32c602420feb0b8fb9adccebb82461e99c5a678cc31e799176d3860e6110c46523e")]

/-- Pseudo-random bytes from a linear congruential generator, and its next state. -/
def randomBytes (state count : Nat) : ByteArray × Nat :=
  (List.range count).foldl
    (fun (bytes, state) _ =>
      let next := (state * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      (bytes.push (next / 2 ^ 56).toUInt8, next))
    (.empty, state)

/-- Compares `sameBytes` with Lean's comparison of the arrays, on equal arrays, on arrays that
differ in one byte at each position, and on arrays of other lengths. -/
def sameBytesAgrees : IO Unit := do
  let mut state := 42
  for size in [0, 1, 2, 31, 32, 33, 64, 257] do
    let (a, next) := randomBytes state size
    state := next
    let copy : ByteArray := ⟨a.data.map id⟩
    check s!"sameBytes should accept a copy of {size} bytes" (sameBytes a copy)
    for at_ in [0:size] do
      let changed := a.set! at_ (a[at_]! + 1)
      check s!"sameBytes should refuse a change at byte {at_} of {size}"
          (sameBytes a changed == (a.data == changed.data) && !sameBytes a changed)
    let (b, next) := randomBytes state size
    state := next
    check s!"sameBytes should agree with == on {size} random bytes"
        (sameBytes a b == (a.data == b.data))
    check s!"sameBytes should refuse a longer array" (!sameBytes a (a.push 0))
    check s!"sameBytes should refuse a shorter array, at {size} bytes"
        (size == 0 || !sameBytes a (a.extract 0 (size - 1)))

/-- A key from 48 bytes of text. -/
def keyOf (text : String) : IO Mac.Key :=
  match Mac.Key.ofSecret? (.wrap text.toUTF8) with
  | some key => pure key
  | none => throw (IO.userError s!"a key of {text.utf8ByteSize} bytes was refused")

/-- The header PyJWT writes for HS384, which is the one header `verify` accepts. -/
def head : String :=
  "eyJhbGciOiJIUzM4NCIsInR5cCI6IkpXVCJ9"

/-- `{"sub":"ada","tenant":"acme","exp":4102444800}` from PyJWT, signed with `key`. -/
def plain : String :=
  head ++ ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ" ++
    ".lYiklZSew2sWchqPlkUIWZpQgGytxhHxBoULQxQS3paMnCsxGPKYGSp0EcD2OS6F"

/-- The same claims with `iss`, `aud`, `iat`, `nbf` of 1700000000, a nested object and a name
with escapes, from PyJWT. -/
def extra : String :=
  head ++
    ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwic3ViIjoiYWRhIiwiYXVkIjpbImEiLCJiIl0sImlhdCI6MTcwMDAwMDAwMCwibmJmIjoxNzAwMDAwMDAwLCJleHAiOjQxMDI0NDQ4MDAsInRlbmFudCI6ImFjbWUiLCJyb2xlcyI6eyJhZG1pbiI6dHJ1ZSwibiI6WzEsMi41LG51bGxdfSwibmFtZSI6IkFkYSBcdTAwZTlcdTRlMmQgXCJxXCIifQ" ++
    ".RN-SlqQ56CPuHol9AypGjBu1RKy-U7bAcV78E-nR9-oFsxjHTEQK9g6SziBEXmlS"

/-- Tokens `verify` must refuse with `key`, each with the refusal and what is wrong with it. The
ones after `kid` carry a valid MAC under `key`. -/
def refused : List (String × Jwt.Refusal × String) :=
  [("eyJhbGciOiJub25lIiwidHlwIjoiSldUIn0.eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.",
      .malformed, "the algorithm none"),
    ("eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.lfk72dp62ocCV09-KIzLddPaoirl2VRC29T1F4OUeCY",
      .malformed, "the algorithm HS256"),
    ("eyJhbGciOiJIUzUxMiIsInR5cCI6IkpXVCJ9.eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.QjstS6iieK8u9YudTd1LbaVZnCDUnOhqzx9i9N0lWFORhKJzYds1N97iVjnEWTSv8ipwW6lWtUpY8tSFV4R-dQ",
      .malformed, "the algorithm HS512"),
    ("eyJhbGciOiJIUzM4NCIsImtpZCI6IjEiLCJ0eXAiOiJKV1QifQ.eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.6c7lUqo_X4FhJLxAB5feHjVkdvYDI3SHgKlLBMjnZs33o_vivHWLnC4Os0OSsiPH",
      .malformed, "a header with kid"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.SSnnphgdWA_HxvNBuLh2Nln_UIQmKJLQqhQDEDBT1U0sI-xcUcsS03nA-oan8mhc",
      .forged, "a MAC under another key"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJleHAiOjQxMDI0NDQ4MDB9.pOMofd1W6HB37l3fddDnN0EY35QDo3UeXypTV6ujcF-kksvCs5vhZo3pQIIYamBA",
      .claims, "no tenant"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiIiLCJleHAiOjQxMDI0NDQ4MDB9.ujf_pn5XDBzU8fZ6QzA0yiGHOUE3DdmKAmSKyWkmwQ0QFUufoeuoqetd-UoCBgsl",
      .claims, "an empty tenant"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwLjV9.0_onFVsJJkEwQZA5Jjrj0_tVvnGbLk5kvBWUzDEZlAw36HRW0Mf5ik0mvpTCH7NY",
      .claims, "an exp with a fraction"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjoiNDEwMjQ0NDgwMCJ9.vVIaOupxHm7QxRp2AdPs0xioIHK-CC7ZQVSb73NUFvgDc34Vg19dLMIPVTTlXgNJ",
      .claims, "an exp as text"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjoxODQ0Njc0NDA3MzcwOTU1MTYxNn0.jsLs47E3zNqmXYYEtbcliD50dNEKDAfZYunvzRH2plgTLvrOsDfgkd6YRsy2Xm5K",
      .claims, "an exp of 2 ^ 64"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwidGVuYW50IjoiZXZpbCIsImV4cCI6NDEwMjQ0NDgwMH0.iB5S0LiEkvsRV5Vk7qFkcrexY9YRwj4Pp2OFOe8Ou5wzY6LYI020ePoL42q_1etJ",
      .claims, "two tenant claims"),
    (head ++ ".bm90IGpzb24.WcjZSLkcUNcWtKzrpXT5ozO7PukDNXa8NfzqN9IlWfj2q16DC94rf6X9A79GhBM6",
      .claims, "a payload that isn't JSON"),
    (head ++
        ".eyJzdWIiOiL_IiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.BQreziHWSgaJwvdIsfHb8-81NtEBgJnzzM2lDr3dOEI-u_NUu4EGiJRfxztuUc1N",
      .claims, "a payload that isn't UTF-8")]

/-- The outcome of `verify` as text, for a failure message. -/
def outcome (result : Except Jwt.Refusal Jwt.Claims) : String :=
  match result with
  | .ok claims => s!"ok {claims.subject} {claims.tenant.id} {claims.expires}"
  | .error refusal => s!"refused {repr refusal}"

/-- Whether `result` accepts with these claims. -/
def accepts (result : Except Jwt.Refusal Jwt.Claims) (subject tenant : String) (expires : UInt64) :
    Bool :=
  match result with
  | .ok claims =>
    claims.subject == subject && claims.tenant.id == tenant && claims.expires == expires
  | .error _ => false

/-- Whether `result` refuses with `refusal`. -/
def refuses (result : Except Jwt.Refusal Jwt.Claims) (refusal : Jwt.Refusal) : Bool :=
  match result with
  | .ok _ => false
  | .error found => found == refusal

def tokens : IO Unit := do
  let key ← keyOf "0123456789abcdef0123456789abcdef0123456789abcdef"
  let other ← keyOf "fedcba9876543210fedcba9876543210fedcba9876543210"
  let now := 1800000000
  check "a key of 47 bytes should be refused" (Mac.Key.ofSecret? (.wrap (filled 47 7))).isNone
  -- Tokens from PyJWT verify, and `sign` writes the same text PyJWT does.
  let read := Jwt.verify [key] now plain
  check s!"PyJWT's token should verify, got {outcome read}" (accepts read "ada" "acme" 4102444800)
  let some tenant := Tenant.ofString? "acme" | throw (IO.userError "acme should be a tenant")
  let signed := Jwt.sign key ⟨"ada", tenant, 4102444800⟩
  check s!"sign should write PyJWT's token, got {signed}" (signed == plain)
  let read := Jwt.verify [key] now extra
  check s!"a token with other claims should verify, got {outcome read}"
      (accepts read "ada" "acme" 4102444800)
  -- A second key on the list verifies, in either position.
  check "the second key on the list should verify"
      (accepts (Jwt.verify [other, key] now plain) "ada" "acme" 4102444800)
  check "the first key on the list should verify"
      (accepts (Jwt.verify [key, other] now plain) "ada" "acme" 4102444800)
  check "no key should refuse" (refuses (Jwt.verify [] now plain) .forged)
  check "another key should refuse" (refuses (Jwt.verify [other] now plain) .forged)
  -- The token is live until the second before `exp`, and from `nbf`.
  check "a token should verify in the second before exp"
      (accepts (Jwt.verify [key] 4102444799 plain) "ada" "acme" 4102444800)
  check "a token should be refused at exp" (refuses (Jwt.verify [key] 4102444800 plain) .expired)
  check "a token should be refused before nbf" (refuses (Jwt.verify [key] 1699999999 extra) .early)
  check "a token should verify at nbf"
      (accepts (Jwt.verify [key] 1700000000 extra) "ada" "acme" 4102444800)
  for (token, refusal, what) in refused do
    let read := Jwt.verify [key] now token
    check s!"a token with {what} should be refused as {repr refusal}, got {outcome read}"
        (refuses read refusal)
  -- A change to any one character is refused.
  let chars := plain.toList
  for at_ in [0:chars.length] do
    let old := chars[at_]!
    let changed := String.ofList (chars.set at_ (if old == 'A' then 'B' else 'A'))
    match Jwt.verify [key] now changed with
    | .ok _ =>
      throw (IO.userError s!"a change at character {at_} should be refused")
    | .error _ =>
      pure ()
  -- A padded MAC is refused. A MAC of 48 bytes has no spare bits to set.
  check "a padded MAC should be refused" (refuses (Jwt.verify [key] now (plain ++ "=")) .malformed)
  check "a token with a fourth part should be refused"
      (refuses (Jwt.verify [key] now (plain ++ ".x")) .malformed)
  check "the empty text should be refused" (refuses (Jwt.verify [key] now "") .malformed)

public def main : IO UInt32 := do
  for (key, message, mac) in vectors do
    let found := hmacSha384 key message
    check s!"hmacSha384 should give {mac} for a message of {message.size} bytes"
        (found.data == (unhex mac).data)
  sameBytesAgrees
  tokens
  IO.println "auth-test: every check passed"
  return 0
