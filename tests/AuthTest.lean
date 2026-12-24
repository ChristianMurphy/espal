module

import Espal

/-!
Tests for `espal-auth` that run OpenSSL, which `lake test` can't, since it checks at compile time
and the MAC is compiled C. `lake exe auth-test` checks `hmacSha256` against the test cases of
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

/-- RFC 4231 test cases 1 to 4, 6 and 7, as key, message and HMAC-SHA256. Case 5 truncates the
MAC, which Espal doesn't. -/
def vectors : List (ByteArray × ByteArray × String) :=
  [(filled 20 0x0b, "Hi There".toUTF8,
      "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"),
    ("Jefe".toUTF8, "what do ya want for nothing?".toUTF8,
      "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"),
    (filled 20 0xaa, filled 50 0xdd,
      "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"),
    (unhex "0102030405060708090a0b0c0d0e0f10111213141516171819", filled 50 0xcd,
      "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"),
    (filled 131 0xaa, "Test Using Larger Than Block-Size Key - Hash Key First".toUTF8,
      "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"),
    (filled 131 0xaa,
      ("This is a test using a larger than block-size key and a larger than block-size data. " ++
          "The key needs to be hashed before being used by the HMAC algorithm.").toUTF8,
      "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2")]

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

/-- A key from 32 bytes of text. -/
def keyOf (text : String) : IO Mac.Key :=
  match Mac.Key.ofSecret? (.wrap text.toUTF8) with
  | some key => pure key
  | none => throw (IO.userError s!"a key of {text.utf8ByteSize} bytes was refused")

/-- The header PyJWT writes for HS256, which is the one header `verify` accepts. -/
def head : String :=
  "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9"

/-- `{"sub":"ada","tenant":"acme","exp":4102444800}` from PyJWT, signed with `key`. -/
def plain : String :=
  head ++ ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ" ++
    ".eSeQ4vNmxUPw-x4mbgeGpwIx8Lgte_jx7zxEzLHYCN8"

/-- The same claims with `iss`, `aud`, `iat`, `nbf` of 1700000000, a nested object and a name
with escapes, from PyJWT. -/
def extra : String :=
  head ++
    ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwic3ViIjoiYWRhIiwiYXVkIjpbImEiLCJiIl0sImlhdCI6MTcwMDAwMDAwMCwibmJmIjoxNzAwMDAwMDAwLCJleHAiOjQxMDI0NDQ4MDAsInRlbmFudCI6ImFjbWUiLCJyb2xlcyI6eyJhZG1pbiI6dHJ1ZSwibiI6WzEsMi41LG51bGxdfSwibmFtZSI6IkFkYSBcdTAwZTlcdTRlMmQgXCJxXCIifQ" ++
    ".Ap4bJZArRCy4on6jW2PA9R-AcdK5DVOh4ANExmtRLtc"

/-- Tokens `verify` must refuse with `key`, each with the refusal and what is wrong with it. The
ones after `kid` carry a valid MAC under `key`. -/
def refused : List (String × Jwt.Refusal × String) :=
  [("eyJhbGciOiJub25lIiwidHlwIjoiSldUIn0.eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.",
      .malformed, "the algorithm none"),
    ("eyJhbGciOiJIUzM4NCIsInR5cCI6IkpXVCJ9.eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.69YA1lOi9jQwiKTo-kbMhAAsLw8eGQZMsCFXnNYWkans6M7AHE5uF-HwcHp8TBtG",
      .malformed, "the algorithm HS384"),
    ("eyJhbGciOiJIUzI1NiIsImtpZCI6IjEiLCJ0eXAiOiJKV1QifQ.eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.ykQEz86TNnL1Gck8LDDKi8bAOnraGHywLhe1YWHjI_k",
      .malformed, "a header with kid"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.BroRYWX2aFMk4DzPmO9lWBdodQs4gt5s43bp8kicLts",
      .forged, "a MAC under another key"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJleHAiOjQxMDI0NDQ4MDB9.PoTWVBJDTgsg3kJyxx7wBtDhIsBRXY03TUPmOCJQLPQ",
      .claims, "no tenant"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiIiLCJleHAiOjQxMDI0NDQ4MDB9.pHHZ7Wzi198nGsabvKdaSxSTgmnW8FFyZzz0qhzXRiw",
      .claims, "an empty tenant"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwLjV9.5ZFi9-7pimkaL818ysum0bvZtSNXe-sReiG6zjokam4",
      .claims, "an exp with a fraction"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjoiNDEwMjQ0NDgwMCJ9.CdWA1Lm7BkFpXI80nuNs7kWMBd8AivDmzuKAoYqqOVg",
      .claims, "an exp as text"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjoxODQ0Njc0NDA3MzcwOTU1MTYxNn0.YUYmFQdnSfD9_pCvamnL3Tr1KU_Cr72uqyJCFh-ua1Y",
      .claims, "an exp of 2 ^ 64"),
    (head ++
        ".eyJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwidGVuYW50IjoiZXZpbCIsImV4cCI6NDEwMjQ0NDgwMH0.jdjjxot_GGmSzEN-PHKleyie-LRP1JG95nPH5vtSydc",
      .claims, "two tenant claims"),
    (head ++ ".bm90IGpzb24.pjibvby1zku6MmzImL1sWOc_bH7V6ynJpxnsRjcTGmI", .claims,
      "a payload that isn't JSON"),
    (head ++
        ".eyJzdWIiOiL_IiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.aCWNtnRCA1AwkVk0MQXm-toQ6vFXS6EgrKT2hmFH9vA",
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
  let key ← keyOf "0123456789abcdef0123456789abcdef"
  let other ← keyOf "fedcba9876543210fedcba9876543210"
  let now := 1800000000
  check "a key of 31 bytes should be refused" (Mac.Key.ofSecret? (.wrap (filled 31 7))).isNone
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
  -- Another spelling of the same MAC is refused: padding, or spare bits that aren't zero.
  check "a padded MAC should be refused" (refuses (Jwt.verify [key] now (plain ++ "=")) .malformed)
  check "a MAC with spare bits set should be refused"
      (refuses (Jwt.verify [key] now ((plain.dropEnd 1).toString ++ "9")) .malformed)
  check "a token with a fourth part should be refused"
      (refuses (Jwt.verify [key] now (plain ++ ".x")) .malformed)
  check "the empty text should be refused" (refuses (Jwt.verify [key] now "") .malformed)

public def main : IO UInt32 := do
  for (key, message, mac) in vectors do
    let found := hmacSha256 key message
    check s!"hmacSha256 should give {mac} for a message of {message.size} bytes"
        (found.data == (unhex mac).data)
  sameBytesAgrees
  tokens
  IO.println "auth-test: every check passed"
  return 0
