module

import Espal

/-!
Tests for `espal-auth` that run OpenSSL, which `lake test` can't, since it checks at compile time
and the MAC is compiled C. `lake exe auth-test` checks `hmacSha384` against the test cases of
RFC 4231, `sameBytes` against Lean's own comparison, and `Jwt.verify` against tokens that PyJWT
2.15.0 and Python's `hmac` module made. It checks `kbkdfSha384` against keys from Python's
`cryptography` package, and `Cursor.verify` against cursors replayed for another scope.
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
def keyOf (text : String) : IO (Mac.Key .accessToken) :=
  match Mac.Key.ofSecret? (.wrap text.toUTF8) with
  | some key => pure key
  | none => throw (IO.userError s!"a key of {text.utf8ByteSize} bytes was refused")

/-- The header PyJWT writes for HS384, which is the one header `verify` accepts. -/
def head : String :=
  "eyJhbGciOiJIUzM4NCIsInR5cCI6IkpXVCJ9"

/-- The issuer the tokens name. -/
def issuer : String :=
  "https://issuer.example"

/-- `{"iss":"https://issuer.example","aud":"api","sub":"ada","tenant":"acme","exp":4102444800}`
from PyJWT, signed with `key`. -/
def plain : String :=
  head ++
    ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0" ++
    ".niOsyL2CLcDU_jNQ-1lJbW9HboMZiN8DqQdfkQU9kKQmw-iH3Q_a6VdqgsIp0Q7n"

/-- The same claims with `aud` as the list `["web","api"]`, `iat`, `nbf` of 1700000000, a nested
object and a name with escapes, from PyJWT. -/
def extra : String :=
  head ++
    ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwic3ViIjoiYWRhIiwiYXVkIjpbIndlYiIsImFwaSJdLCJpYXQiOjE3MDAwMDAwMDAsIm5iZiI6MTcwMDAwMDAwMCwiZXhwIjo0MTAyNDQ0ODAwLCJ0ZW5hbnQiOiJhY21lIiwicm9sZXMiOnsiYWRtaW4iOnRydWUsIm4iOlsxLDIuNSxudWxsXX0sIm5hbWUiOiJBZGEgXHUwMGU5XHU0ZTJkIFwicVwiIn0" ++
    ".beh5h22tuq8YQ1b_Y4anXTdqvBjGrls0WN8UdjKa8gIZl5XGCoZzgcTU40pi9Ch4"

/-- The claims of `plain` with `aud` as the list `["api"]`, from PyJWT. -/
def listed : String :=
  head ++
    ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjpbImFwaSJdLCJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ" ++
    ".x_yWY4cRlw1p5bSVCti2Cp3ORL2FdKdmHqOdh5QimaKAjEPmzFCoLJMNOU_-0fFw"

/-- Tokens `verify` must refuse with `key`, each with the refusal and what is wrong with it. The
ones after `kid` carry a valid MAC under `key`. -/
def refused : List (String × Jwt.Refusal × String) :=
  [("eyJhbGciOiJub25lIiwidHlwIjoiSldUIn0.eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.",
      .malformed, "the algorithm none"),
    ("eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.JsHktF6lXAJ42juaSf5wLGrdIHZUEvjTunHFu-xBaGM",
      .malformed, "the algorithm HS256"),
    ("eyJhbGciOiJIUzUxMiIsInR5cCI6IkpXVCJ9.eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.Po8x1Ogp_knSpSBG7nFC0t7dEMilO1EKNGFrvoUgzdJUPePF-hL0ZrGMPGJW6UlwrfyVHis3OzvqSb7nDDzEWg",
      .malformed, "the algorithm HS512"),
    ("eyJhbGciOiJIUzM4NCIsImtpZCI6IjEiLCJ0eXAiOiJKV1QifQ.eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.3a-p7YJlz5TTCd1l22GpGQsSUajSBCL3VkkUcF7s6rzbCNFr7ttcgI5ssPCmOJlv",
      .malformed, "a header with kid"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.8yz9dahXfJY_wC83PvtIWxiHXkeNu8pwhPSXthrEj2HTQOU7j88UwuWxDbh4IR0f",
      .forged, "a MAC under another key"),
    (head ++
        ".eyJhdWQiOiJhcGkiLCJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.edfVVHDndxBp-8Gtth5MjBtDz3BrYHnZPdBw4JTb8-QEh2dGUOwMzlU_tmoZsviw",
      .claims, "no iss"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.65-zseQ2t8Pw_XJzRMANVv2GFqzLFycPQfPoSe0rhIJQxnUhIe0JM9xCxGkNME0W",
      .claims, "no aud"),
    (head ++
        ".eyJpc3MiOjcsImF1ZCI6ImFwaSIsInN1YiI6ImFkYSIsInRlbmFudCI6ImFjbWUiLCJleHAiOjQxMDI0NDQ4MDB9.YaQPNvYHrO3XT1I_DqPVK1sH83QawRtRg-6vD4KsUsEW6Wh60QGFjrFcWRoFHqd7",
      .claims, "an iss that isn't text"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjo3LCJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.4AssV5OJt8pZfzuUn0zry7ZiLA8mBJBP3mEmVhQegWF3KoILCTArPjLmRefdavBZ",
      .claims, "an aud that isn't text or a list"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjpbImFwaSIsN10sInN1YiI6ImFkYSIsInRlbmFudCI6ImFjbWUiLCJleHAiOjQxMDI0NDQ4MDB9.aaj1M9PdqfI9cp1fuDam3VPGjAFPfCAM06sjd790jyfMNObbwOlTkUadXM_OxaA1",
      .claims, "an aud list that holds a number"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiaXNzIjoiaHR0cHM6Ly9pc3N1ZXIuZXhhbXBsZSIsImF1ZCI6ImFwaSIsInN1YiI6ImFkYSIsInRlbmFudCI6ImFjbWUiLCJleHAiOjQxMDI0NDQ4MDB9.rBjKZdRAzPRRrwA_08kDj1JvUH7s0HYJVnssj-tikDFVqUtVtxPHx4xQ0QFuBG7x",
      .claims, "two iss claims"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL290aGVyLmV4YW1wbGUiLCJhdWQiOiJhcGkiLCJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.Jtgdawr0Pe6cA7ThdPg0uh-9P1EQpAayxdgzWd13fbml6fJJ-MwU5_kE-Vdm6LmP",
      .issuer, "another issuer"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL0lTU1VFUi5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.ccIMbxU4xzQ2cztzOkLQswKCyBW3YPklHE_hhVYlnCu70S96KvwVr-b6tjsPvfN3",
      .issuer, "the issuer in another letter case"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlLyIsImF1ZCI6ImFwaSIsInN1YiI6ImFkYSIsInRlbmFudCI6ImFjbWUiLCJleHAiOjQxMDI0NDQ4MDB9.r0hmHHrV3dLbDWi_y6dwGOPoYsiOiWx_osvk_1xxa34lrUXyiwO7zCrxjC7Lgxv_",
      .issuer, "the issuer with a slash added"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoid2ViIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.UDYxoGe1Smv6zfIP1cKhhlF8gDgmf-wdTiO0TlIasvEid9lN-TcItU1nJWKlO11f",
      .audience, "another audience"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpMiIsInN1YiI6ImFkYSIsInRlbmFudCI6ImFjbWUiLCJleHAiOjQxMDI0NDQ4MDB9.tNY98lTHFs480QKG51GRYThoPTbEKkplwiPDqb0d9ug6l9uGU5TEisTYqvFtMm_K",
      .audience, "an audience that starts with ours"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjpbIndlYiIsIm1vYmlsZSJdLCJzdWIiOiJhZGEiLCJ0ZW5hbnQiOiJhY21lIiwiZXhwIjo0MTAyNDQ0ODAwfQ.0E6anUnsH9uaCbwA8_asccBkA5vM15R7wa05uqAHVdpKnQCGsCWI7D0yzzsQ6Mpx",
      .audience, "an aud list without ours"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjpbXSwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMH0.29BdjJUADxI_Q5gDcaLmqLzONvMf1PumzDeBFg9ejVPjGUaQPxx4U3nB5SZv4PUt",
      .audience, "an empty aud list"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwiZXhwIjo0MTAyNDQ0ODAwfQ.-DVYq9bEYy3ZX-tWrAA9X5cIcZ7fBSoYjMgo6N28OekkZpCRI5xYForLUAuXw0qk",
      .claims, "no tenant"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiIiwiZXhwIjo0MTAyNDQ0ODAwfQ.3yktSB2_SSdaG7wksit_piNwTzKncxv2NxPZICTns1XOcqm-cKEpSfH2AG4cj6ml",
      .claims, "an empty tenant"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6NDEwMjQ0NDgwMC41fQ.aS_lltLOoBy7F1aV0jLkKEoUakSvMb6hN2fX0j-pYSnqpMPEWHP-ymXdNxkHwEtH",
      .claims, "an exp with a fraction"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6IjQxMDI0NDQ4MDAifQ.x2xhsdkyw3U4EG2wbP9fv9ZqeMgNpH20YKNNdHH_Epy4K5AHfHa7CpRjcKbyy3IC",
      .claims, "an exp as text"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsImV4cCI6MTg0NDY3NDQwNzM3MDk1NTE2MTZ9.56X5dXDilLsjXOCPzR6pfIKAnsI2i4jobmdmg4vINclZa-_DRh-16IJM2t_-oBoU",
      .claims, "an exp of 2 ^ 64"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoiYWRhIiwidGVuYW50IjoiYWNtZSIsInRlbmFudCI6ImV2aWwiLCJleHAiOjQxMDI0NDQ4MDB9.eTSpP0v08BxGsikA0_Ua2dq8SPpxst92Eo7G7Q-Mjgq6Yv3L0L7Vi015zYyAMmhX",
      .claims, "two tenant claims"),
    (head ++ ".bm90IGpzb24.WcjZSLkcUNcWtKzrpXT5ozO7PukDNXa8NfzqN9IlWfj2q16DC94rf6X9A79GhBM6",
      .claims, "a payload that isn't JSON"),
    (head ++
        ".eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwiYXVkIjoiYXBpIiwic3ViIjoi_yIsInRlbmFudCI6ImFjbWUiLCJleHAiOjQxMDI0NDQ4MDB9.-r5y64cU1TntsIZChqcdlZzTDiWarN6rPISrdV07y7ZIGi2kSi6OZSIcJVRzBbsc",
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
  let rules : Jwt.Rules := ⟨[key], issuer, "api"⟩
  check "a key of 47 bytes should be refused" (Mac.Key.ofSecret? (.wrap (filled 47 7))).isNone
  -- Tokens from PyJWT verify, and `sign` writes the same text PyJWT does.
  let read := Jwt.verify rules now plain
  check s!"PyJWT's token should verify, got {outcome read}" (accepts read "ada" "acme" 4102444800)
  let some tenant := Tenant.ofString? "acme" | throw (IO.userError "acme should be a tenant")
  let signed := Jwt.sign rules key ⟨"ada", tenant, 4102444800⟩
  check s!"sign should write PyJWT's token, got {signed}" (signed == plain)
  let read := Jwt.verify rules now extra
  check s!"a token with other claims should verify, got {outcome read}"
      (accepts read "ada" "acme" 4102444800)
  -- `aud` may be a list, and the rules' issuer and audience decide.
  check "an aud list of one should verify"
      (accepts (Jwt.verify rules now listed) "ada" "acme" 4102444800)
  check "rules with another issuer should refuse"
      (refuses (Jwt.verify { rules with issuer := "https://other.example" } now plain) .issuer)
  check "rules with another audience should refuse"
      (refuses (Jwt.verify { rules with audience := "web" } now plain) .audience)
  check "rules with the list's other audience should verify"
      (accepts (Jwt.verify { rules with audience := "web" } now extra) "ada" "acme" 4102444800)
  check "rules with an audience the list lacks should refuse"
      (refuses (Jwt.verify { rules with audience := "mobile" } now extra) .audience)
  -- A second key on the list verifies, in either position.
  check "the second key on the list should verify"
      (accepts (Jwt.verify { rules with keys := [other, key] } now plain) "ada" "acme" 4102444800)
  check "the first key on the list should verify"
      (accepts (Jwt.verify { rules with keys := [key, other] } now plain) "ada" "acme" 4102444800)
  check "no key should refuse" (refuses (Jwt.verify { rules with keys := [] } now plain) .forged)
  check "another key should refuse"
      (refuses (Jwt.verify { rules with keys := [other] } now plain) .forged)
  -- The token is live until the second before `exp`, and from `nbf`.
  check "a token should verify in the second before exp"
      (accepts (Jwt.verify rules 4102444799 plain) "ada" "acme" 4102444800)
  check "a token should be refused at exp" (refuses (Jwt.verify rules 4102444800 plain) .expired)
  check "a token should be refused before nbf" (refuses (Jwt.verify rules 1699999999 extra) .early)
  check "a token should verify at nbf"
      (accepts (Jwt.verify rules 1700000000 extra) "ada" "acme" 4102444800)
  for (token, refusal, what) in refused do
    let read := Jwt.verify rules now token
    check s!"a token with {what} should be refused as {repr refusal}, got {outcome read}"
        (refuses read refusal)
  -- A change to any one character is refused.
  let chars := plain.toList
  for at_ in [0:chars.length] do
    let old := chars[at_]!
    let changed := String.ofList (chars.set at_ (if old == 'A' then 'B' else 'A'))
    match Jwt.verify rules now changed with
    | .ok _ =>
      throw (IO.userError s!"a change at character {at_} should be refused")
    | .error _ =>
      pure ()
  -- A padded MAC is refused. A MAC of 48 bytes has no spare bits to set.
  check "a padded MAC should be refused" (refuses (Jwt.verify rules now (plain ++ "=")) .malformed)
  check "a token with a fourth part should be refused"
      (refuses (Jwt.verify rules now (plain ++ ".x")) .malformed)
  check "the empty text should be refused" (refuses (Jwt.verify rules now "") .malformed)
  -- `authenticate` reads the bearer token at the clock's second, and logs a refusal.
  let named (clock : Nat) (values : List String) : Option (String × String) × List String :=
    let (identity, after) := (Jwt.authenticate rules { authorization := values }).eval { clock }
    (identity.map fun identity => (identity.tenant.id, identity.subject), after.logs)
  let bearer := "Bearer " ++ plain
  check
      s!"a bearer token should name its tenant and subject, got {repr (named 1800000000000 [bearer])}"
      (named 1800000000000 [bearer] == (some ("acme", "ada"), []))
  check "the scheme's letter case should make no difference"
      (named 1800000000000 ["bearer " ++ plain] == (some ("acme", "ada"), []))
  check "a token should name its member in the last millisecond before exp"
      (named 4102444799999 [bearer] == (some ("acme", "ada"), []))
  check s!"a token should name nobody at exp, got {repr (named 4102444800000 [bearer])}"
      (named 4102444800000 [bearer] ==
        (none, ["refused a bearer token: Espal.Jwt.Refusal.expired"]))
  check "a token with a character added should name nobody, and the log shouldn't hold it"
      (named 1800000000000 [bearer ++ "A"] ==
        (none, ["refused a bearer token: Espal.Jwt.Refusal.malformed"]))
  check "a request with no header should name nobody and log nothing"
      (named 1800000000000 [] == (none, []))
  check "a request with two headers should name nobody and log nothing"
      (named 1800000000000 [bearer, bearer] == (none, []))
  check "another scheme should name nobody and log nothing"
      (named 1800000000000 ["Basic " ++ plain] == (none, []))
  check "a second space before the token should name nobody"
      ((named 1800000000000 ["Bearer  " ++ plain]).1.isNone)

/-- Roots, labels and the keys that the counter-mode KDF of NIST SP 800-108 gives with
HMAC-SHA384. Python's `cryptography` 50.0.1 computed them, and one HMAC over the counter, the
label, a zero byte and the length gives the same bytes. The last root is longer than a block. -/
def derived : List (ByteArray × String × String) :=
  let text := "0123456789abcdef0123456789abcdef0123456789abcdef".toUTF8
  let counted : ByteArray := ⟨(Array.range 48).map (·.toUInt8)⟩
  let long := filled 131 0xaa
  [(text, "espal/access-token",
      "d252eba4f002df2915829acb5b970bf44c31a54c825ba9658464cf6141e7d5f7fa6bc7e6a65915e01be81078616b4a71"),
    (text, "espal/session",
      "d73bef2c6e600dd785923a896e8bf8f2e9711cc9d061b5324d4d63b199550177e32eedaed5352280fe6a1b794345cde7"),
    (text, "espal/cursor",
      "e8de8ae1338b4680841c36f806c03e083f847893fd639199481b07c7bc1b874839dcccd522cee973dada24d38d72f5ae"),
    (text, "espal/csrf",
      "89a174684264879c08b5ffaf1b293b1eb4e4cedcd5cbe2018a58144508b3197da5cd282f7892000dcde6c6353fa7cd34"),
    (text, "",
      "6493a03468537149bf06c8a13ad4a5ce8f31eea8235fc37b6f45c59cfb49159f36b1d3e6c69e9a86be10ef47a85745ea"),
    (counted, "espal/access-token",
      "e5913becfec01760853f74145cf3f3693b6705fe69b9be9796c93a3a14c9aad3f4e39a5680d1e805a6ab156a4e9aeae7"),
    (counted, "espal/cursor",
      "50096e31298f18df9ea2ee72907db61b9ed0aa82cacff60b357d3143600efaf97590f8db567a64d59a9f6b89d0bd26a4"),
    (long, "espal/session",
      "2e2cb8e2c012169b489cda192cdbda75a23c57bce4ba1f930eced0263bbcb5ce53fdf48d039034ed8c6a2bec0c0baf6a"),
    (long, "espal/csrf",
      "27b833910eb17ca6ce8c059a1863eddcf7481aa5b16cefe08df31405cc3cfaa7d3501b3967f1e9e998a0ee7b6353e250")]

/-- The bytes of the key of `kind` that `root` gives. -/
def keyBytes (root : Mac.Root) (kind : Mac.Kind) : IO ByteArray :=
  match root.key? kind with
  | some key => pure key.secret.reveal
  | none => throw (IO.userError s!"the root gave no key for {repr kind}")

def kinds : IO Unit := do
  for (root, label, key) in derived do
    let found := kbkdfSha384 root label.toUTF8
    check
        s!"kbkdfSha384 should give {key} for the label {label.quote} and a root of {root.size} bytes"
        (found.data == (unhex key).data)
  check "an empty root should give no bytes" ((kbkdfSha384 .empty "espal/cursor".toUTF8).size == 0)
  check "a root of one byte should give 48 bytes"
      ((kbkdfSha384 (filled 1 7) "espal/cursor".toUTF8).size == 48)
  check "a root of 47 bytes should be refused" (Mac.Root.ofSecret? (.wrap (filled 47 7))).isNone
  let text := "0123456789abcdef0123456789abcdef0123456789abcdef"
  let some root := Mac.Root.ofSecret? (.wrap text.toUTF8)
    | throw (IO.userError "a root of 48 bytes was refused")
  let some old := Mac.Root.ofSecret? (.wrap (filled 131 0xaa))
    | throw (IO.userError "a root of 131 bytes was refused")
  -- Each kind's key is the KDF's result for the kind's label, and the four differ.
  let all : List Mac.Kind := [.accessToken, .session, .cursor, .csrf]
  let mut seen : List (Array UInt8) := []
  for kind in all do
    let bytes ← keyBytes root kind
    check s!"the key for {repr kind} should be the KDF's result for {kind.label}"
        (bytes.data == (kbkdfSha384 text.toUTF8 kind.label.toUTF8).data)
    check s!"the key for {repr kind} should hold 48 bytes" (bytes.size == 48)
    check s!"the key for {repr kind} should differ from the root and the other kinds' keys"
        (bytes.data != text.toUTF8.data && !seen.contains bytes.data)
    seen := bytes.data :: seen
  check "the session key should be the vector's"
      ((← keyBytes root .session).data ==
        (unhex
            "d73bef2c6e600dd785923a896e8bf8f2e9711cc9d061b5324d4d63b199550177e32eedaed5352280fe6a1b794345cde7").data)
  -- A list of roots gives its keys in the roots' order.
  let listed := (Mac.keys [root, old] .csrf).map (·.secret.reveal.data)
  check "two roots should give two keys, the first root's first"
      (listed ==
        [(unhex
              "89a174684264879c08b5ffaf1b293b1eb4e4cedcd5cbe2018a58144508b3197da5cd282f7892000dcde6c6353fa7cd34").data,
          (unhex
              "27b833910eb17ca6ce8c059a1863eddcf7481aa5b16cefe08df31405cc3cfaa7d3501b3967f1e9e998a0ee7b6353e250").data])
  -- A token signed with the derived access-token key verifies under it. The root used as a raw
  -- key is another key, and so is the old root's.
  let some signing := root.key? .accessToken
    | throw (IO.userError "the root gave no access-token key")
  let some raw := Mac.Key.ofSecret? (.wrap text.toUTF8)
    | throw (IO.userError "a raw key of 48 bytes was refused")
  let some tenant := Tenant.ofString? "acme" | throw (IO.userError "acme should be a tenant")
  let rules : Jwt.Rules := ⟨Mac.keys [root, old] .accessToken, issuer, "api"⟩
  let token := Jwt.sign rules signing ⟨"ada", tenant, 4102444800⟩
  check "a token under the derived key should verify"
      (accepts (Jwt.verify rules 1800000000 token) "ada" "acme" 4102444800)
  check "the root as a raw key should refuse the token"
      (refuses (Jwt.verify { rules with keys := [raw] } 1800000000 token) .forged)
  check "the old root's key alone should refuse the token"
      (refuses (Jwt.verify { rules with keys := Mac.keys [old] .accessToken } 1800000000 token)
        .forged)
  check "a token under the raw key should be refused by the derived keys"
      (refuses (Jwt.verify rules 1800000000 plain) .forged)

/-- Whether `result` is the position `bytes`. -/
def gives (result : Except Cursor.Refusal ByteArray) (bytes : ByteArray) : Bool :=
  match result with
  | .ok position => position.data == bytes.data
  | .error _ => false

/-- Whether `result` is the refusal `refusal`. -/
def turnsAway (result : Except Cursor.Refusal ByteArray) (refusal : Cursor.Refusal) : Bool :=
  match result with
  | .ok _ => false
  | .error found => found == refusal

/-- `text` with its part before the `.` replaced by `bytes` in base64url. -/
def withPayload (text : String) (bytes : ByteArray) : String :=
  Base64Url.encode bytes ++ String.ofList (text.toList.dropWhile (· != '.'))

def cursors : IO Unit := do
  let rootText := "0123456789abcdef0123456789abcdef0123456789abcdef"
  let some root := Mac.Root.ofSecret? (.wrap rootText.toUTF8)
    | throw (IO.userError "a root of 48 bytes was refused")
  let some other := Mac.Root.ofSecret? (.wrap (filled 131 0xaa))
    | throw (IO.userError "a root of 131 bytes was refused")
  let some key := root.key? .cursor | throw (IO.userError "the root gave no cursor key")
  let some acme := Tenant.ofString? "acme" | throw (IO.userError "acme should be a tenant")
  let some globex := Tenant.ofString? "globex" | throw (IO.userError "globex should be a tenant")
  let keys := Mac.keys [root] .cursor
  let scope : Cursor.Scope := ⟨some acme, ["assessments"], [("class", "7"), ("sort", "-due")]⟩
  -- The position holds a `0` and a `1`, the two bytes a frame writes in two.
  let position := "2026-01-05".toUTF8 ++ ⟨#[0, 1]⟩ ++ "id42".toUTF8
  let expires : UInt64 := 4102444800
  let now := 1800000000
  -- Python's `hmac` and `struct` modules wrote these two from the same key, scope and position.
  let fromPython :=
    "AAAAAPSGVwAyMDI2LTAxLTA1AAFpZDQy.YkDfrIrnFVeiUuAKa7XL3vDtUuQ5A6y6DG7bR8bKtNYCf9ebw9BKQD7K_6rzpztQ"
  let bare := "AAAAAPSGVwA.9JEKAvF9-pfivAZNYpHQo6pqtIFyHq4LgG-jjrHLtcw_YUvcSOXcMzHpO6CR2nDH"
  let cursor := Cursor.sign key scope expires position
  check s!"sign should write Python's cursor, and wrote {cursor}" (cursor == fromPython)
  check "verify should read the position back"
      (gives (Cursor.verify keys scope now cursor) position)
  let open_ : Cursor.Scope := ⟨none, ["fortunes"], []⟩
  check "sign should write Python's cursor for no tenant, no filters and an empty position"
      (Cursor.sign key open_ expires .empty == bare)
  check "verify should read an empty position" (gives (Cursor.verify keys open_ now bare) .empty)
  -- A cursor replayed against any other scope has the wrong MAC.
  let elsewhere : List (String × Cursor.Scope) :=
    [("another tenant", { scope with tenant := some globex }),
      ("no tenant", { scope with tenant := none }),
      ("another collection", { scope with collection := ["results"] }),
      ("a collection that the cursor's is the start of",
        { scope with collection := ["assessments", "7"] }),
      ("a collection of one segment that holds a `/`",
        { scope with collection := ["assessments/7"] }),
      ("the collection's segment split in two", { scope with collection := ["assess", "ments"] }),
      ("no collection", { scope with collection := [] }),
      ("another filter value", { scope with filters := [("class", "8"), ("sort", "-due")] }),
      ("another sort order", { scope with filters := [("class", "7"), ("sort", "due")] }),
      ("no filters", { scope with filters := [] }),
      ("one filter fewer", { scope with filters := [("class", "7")] }),
      ("one filter more",
        { scope with filters := [("class", "7"), ("sort", "-due"), ("term", "2")] }),
      ("the filters in another order",
        { scope with filters := [("sort", "-due"), ("class", "7")] }),
      ("a byte moved from a filter's name to its value",
        { scope with filters := [("clas", "s7"), ("sort", "-due")] }),
      ("a byte moved from one filter to the next",
        { scope with filters := [("class", "7s"), ("ort", "-due")] }),
      ("a byte moved from the collection to a filter",
        { scope with
          collection := ["assessment"], filters := [("sclass", "7"), ("sort", "-due")] }),
      ("the tenant's name moved into the collection",
        { scope with
          tenant := none, collection := ["acme", "assessments"] })]
  for (name, moved) in elsewhere do
    check s!"a cursor should be refused as forged for {name}"
        (turnsAway (Cursor.verify keys moved now cursor) .forged)
  -- A changed expiry or position no longer matches the MAC.
  let later := Cursor.payload (expires + 1) position
  check "a cursor with a later expiry should be forged"
      (turnsAway (Cursor.verify keys scope now (withPayload cursor later)) .forged)
  check "a cursor with another position should be forged"
      (turnsAway
        (Cursor.verify keys scope now (withPayload cursor (Cursor.payload expires "id43".toUTF8)))
        .forged)
  check "a cursor with a longer position should be forged"
      (turnsAway
        (Cursor.verify keys scope now
          (withPayload cursor (Cursor.payload expires (position.push 0))))
        .forged)
  check "a cursor whose expiry's last byte moved into the position should be forged"
      (turnsAway
        (Cursor.verify keys scope now
          (withPayload cursor ((⟨#[0]⟩ : ByteArray) ++ Cursor.payload expires position)))
        .forged)
  check "one scope's MAC on another scope's cursor should be forged"
      (turnsAway
        (Cursor.verify keys scope now
          (String.ofList (cursor.toList.takeWhile (· != '.')) ++
            String.ofList (bare.toList.dropWhile (· != '.'))))
        .forged)
  -- The expiry.
  check "a cursor should be accepted one second before its expiry"
      (gives (Cursor.verify keys scope 4102444799 cursor) position)
  check "a cursor should be refused at its expiry"
      (turnsAway (Cursor.verify keys scope 4102444800 cursor) .expired)
  check "a cursor should be refused after its expiry"
      (turnsAway (Cursor.verify keys scope 4102444801 cursor) .expired)
  check "a cursor that expires at zero should be refused at zero"
      (turnsAway (Cursor.verify keys scope 0 (Cursor.sign key scope 0 position)) .expired)
  let last : UInt64 := 18446744073709551615
  check "the last expiry should read back"
      (gives (Cursor.verify keys scope now (Cursor.sign key scope last position)) position)
  -- Keys.
  check "another root's key should refuse the cursor"
      (turnsAway (Cursor.verify (Mac.keys [other] .cursor) scope now cursor) .forged)
  check "no keys should refuse the cursor" (turnsAway (Cursor.verify [] scope now cursor) .forged)
  check "an old root after a new one should still accept the cursor"
      (gives (Cursor.verify (Mac.keys [other, root] .cursor) scope now cursor) position)
  -- An access token is no cursor, and a cursor is no access token.
  check "an access token should be refused as a cursor"
      (turnsAway (Cursor.verify keys scope now plain) .malformed)
  let rules : Jwt.Rules := ⟨Mac.keys [root] .accessToken, issuer, "api"⟩
  check "a cursor should be refused as an access token"
      (refuses (Jwt.verify rules now cursor) .malformed)
  -- Text that isn't a cursor.
  let payloadText := String.ofList (cursor.toList.takeWhile (· != '.'))
  let macText := String.ofList ((cursor.toList.dropWhile (· != '.')).drop 1)
  let broken : List (String × String) :=
    [("the empty text", ""), ("no dot", payloadText ++ macText), ("a dot alone", "."),
      ("no MAC part", payloadText), ("a third part", cursor ++ "." ++ macText),
      ("padding", payloadText ++ "=." ++ macText), ("a space", payloadText ++ " ." ++ macText),
      ("a character outside base64url", payloadText ++ "+." ++ macText),
      ("a payload of seven bytes", Base64Url.encode (filled 7 0) ++ "." ++ macText),
      ("an empty payload", "." ++ macText)]
  for (name, text) in broken do
    check s!"{name} should be refused as malformed"
        (turnsAway (Cursor.verify keys scope now text) .malformed)
  check "an empty MAC should be forged"
      (turnsAway (Cursor.verify keys scope now (payloadText ++ ".")) .forged)
  check "a MAC cut short should be forged"
      (turnsAway
        (Cursor.verify keys scope now (String.ofList (cursor.toList.take (cursor.length - 4))))
        .forged)
  check "the parts swapped should not be accepted"
      (!gives (Cursor.verify keys scope now (macText ++ "." ++ payloadText)) position)

/-- Whether `result` holds `position`. -/
def starts {π : Type} [BEq π] (result : Except Cursor.Refusal (After π)) (position : Option π) :
    Bool :=
  match result with
  | .ok after => after.position? == position
  | .error _ => false

/-- Whether `result` is the refusal `refusal`. -/
def stops {π : Type} (result : Except Cursor.Refusal (After π)) (refusal : Cursor.Refusal) : Bool :=
  match result with
  | .ok _ => false
  | .error found => found == refusal

def pagers : IO Unit := do
  let some root := Mac.Root.ofSecret? (.wrap (filled 48 0x0b))
    | throw (IO.userError "a root of 48 bytes was refused")
  let some newer := Mac.Root.ofSecret? (.wrap (filled 48 0x0c))
    | throw (IO.userError "a root of 48 bytes was refused")
  let some acme := Tenant.ofString? "acme" | throw (IO.userError "acme should be a tenant")
  let some globex := Tenant.ofString? "globex" | throw (IO.userError "globex should be a tenant")
  let pager := Pager.ofKeys (Mac.keys [root] .cursor)
  let path := ["classes", "7", "assessments"]
  let query : Query := [("limit", "10"), ("sort", "-due"), ("cursor", "old")]
  let scope := Paging.scope (some acme) path query
  let position : String × Nat := ("2026-01-05", 42)
  let expires : UInt64 := 2000
  let link := Paging.next pager scope expires path query position
  check "a next link should keep the path" (link.path == path)
  check "a next link should keep the query and replace the cursor"
      (link.query.map (·.1) == ["limit", "sort", "cursor"] &&
        (link.query.filter (·.1 == "cursor")).length == 1 &&
        link.query.find? (·.1 == "cursor") != some ("cursor", "old"))
  check "a next link's URL should hold no `>`" (!(toString link).contains '>')
  let read (tenant : Option Tenant) (path : List String) (query : Query) (seconds : Nat := 1000) :
    Except Cursor.Refusal (After (String × Nat)) :=
    Paging.after? pager (Paging.scope tenant path query) seconds query
  check "the next link's request should start at the position"
      (starts (read (some acme) link.path link.query) (some position))
  check "a request with no cursor should start at the first page"
      (starts (read (some acme) path [("limit", "10")]) none)
  let cursor := ((link.query.find? (·.1 == "cursor")).map (·.2)).getD ""
  check "another page size should keep the cursor good"
      (starts (read (some acme) path [("limit", "50"), ("sort", "-due"), ("cursor", cursor)])
        (some position))
  check "`limit` moved after the sort should keep the cursor good"
      (starts (read (some acme) path [("sort", "-due"), ("limit", "10"), ("cursor", cursor)])
        (some position))
  check "another sort should refuse the cursor"
      (stops (read (some acme) path [("limit", "10"), ("sort", "due"), ("cursor", cursor)]) .forged)
  check "a parameter the cursor wasn't signed with should refuse it"
      (stops (read (some acme) path (link.query ++ [("term", "2")])) .forged)
  check "another tenant should refuse the cursor"
      (stops (read (some globex) link.path link.query) .forged)
  check "no tenant should refuse the cursor" (stops (read none link.path link.query) .forged)
  check "another class in the path should refuse the cursor"
      (stops (read (some acme) ["classes", "8", "assessments"] link.query) .forged)
  check "a path of one segment with the same text should refuse the cursor"
      (stops (read (some acme) ["classes/7/assessments"] link.query) .forged)
  check "the cursor should be refused at its expiry"
      (stops (read (some acme) link.path link.query 2000) .expired)
  check "two cursors should be refused"
      (stops (read (some acme) path (link.query ++ [("cursor", cursor)])) .malformed)
  check "a position of another type should be refused"
      (match
        Paging.after? (π := Nat) pager (Paging.scope (some acme) link.path link.query) 1000
          link.query with
      | .error .malformed => true
      | _ => false)
  -- Rotation. A new root goes first, and the old one still reads its cursors.
  let rotated := Pager.ofKeys (Mac.keys [newer, root] .cursor)
  check "a pager with a newer key first should still read the old cursor"
      (starts (Paging.after? (π := String × Nat) rotated scope 1000 link.query) (some position))
  let fresh := Paging.next rotated scope expires path query position
  check "a pager should sign with its first key"
      (stops (read (some acme) fresh.path fresh.query) .forged &&
        starts (Paging.after? (π := String × Nat) rotated scope 1000 fresh.query) (some position))
  let empty := Pager.ofKeys []
  check "a pager with no keys should read nothing it writes"
      (stops
        (Paging.after? (π := String × Nat) empty scope 1000
          (Paging.next empty scope expires path query position).query)
        .malformed)

public def main : IO UInt32 := do
  for (key, message, mac) in vectors do
    let found := hmacSha384 key message
    check s!"hmacSha384 should give {mac} for a message of {message.size} bytes"
        (found.data == (unhex mac).data)
  sameBytesAgrees
  tokens
  kinds
  cursors
  pagers
  IO.println "auth-test: every check passed"
  return 0
