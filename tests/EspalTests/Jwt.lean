module

import Espal
meta import Espal

/-!
Tests for base64url and for the parts of `Jwt` that need no MAC. OpenSSL computes the MAC in
compiled C, so `lake exe auth-test` checks `Jwt.verify` and `Jwt.sign`.
-/

open Espal

namespace JwtTests

/-- The text `Base64Url.encode` writes for `text`'s bytes. -/
meta def encoded (text : String) : String :=
  Base64Url.encode text.toUTF8

/-- The text whose bytes `Base64Url.decode?` reads from `text`. -/
meta def decoded (text : String) : Option String :=
  (Base64Url.decode? text).bind String.fromUTF8?

-- The test vectors of RFC 4648 section 10, without padding.
#guard encoded "" == ""

#guard encoded "f" == "Zg"

#guard encoded "fo" == "Zm8"

#guard encoded "foo" == "Zm9v"

#guard encoded "foob" == "Zm9vYg"

#guard encoded "fooba" == "Zm9vYmE"

#guard encoded "foobar" == "Zm9vYmFy"

#guard decoded "" == some ""

#guard decoded "Zg" == some "f"

#guard decoded "Zm8" == some "fo"

#guard decoded "Zm9v" == some "foo"

#guard decoded "Zm9vYg" == some "foob"

#guard decoded "Zm9vYmE" == some "fooba"

#guard decoded "Zm9vYmFy" == some "foobar"

-- The last two characters of the alphabet are `-` and `_`, where base64 has `+` and `/`.
#guard Base64Url.encode ⟨#[0xfb, 0xff, 0xfe]⟩ == "-__-"

#guard (Base64Url.decode? "-__-").map (·.data) == some #[0xfb, 0xff, 0xfe]

#guard (Base64Url.decode? "+//+").isNone

-- Padding, a lone character and a character outside the alphabet are refused.
#guard (Base64Url.decode? "Zg==").isNone

#guard (Base64Url.decode? "Zm8=").isNone

#guard (Base64Url.decode? "Z").isNone

#guard (Base64Url.decode? "Zm9vY").isNone

#guard (Base64Url.decode? "Zm 9").isNone

#guard (Base64Url.decode? "Zm9v\n").isNone

#guard (Base64Url.decode? "Zé").isNone

-- `Zh` and `Zm9` spell the bytes of `Zg` and `Zm8` with a spare bit set, and are refused.
#guard (Base64Url.decode? "Zh").isNone

#guard (Base64Url.decode? "Zm9").isNone

-- The one header `verify` accepts is this JSON text, and no other spelling of it.
#guard Jwt.lead == encoded "{\"alg\":\"HS384\",\"typ\":\"JWT\"}" ++ "."

-- A token splits at the header and at the next `.`.
#guard Jwt.parts? (Jwt.lead ++ "abc.def") == some ("abc", "def")

#guard Jwt.parts? (Jwt.lead ++ ".") == some ("", "")

#guard Jwt.parts? (Jwt.lead ++ "abc.def.ghi") == some ("abc", "def.ghi")

#guard (Jwt.parts? (Jwt.lead ++ "abc")).isNone

#guard (Jwt.parts? "abc.def.ghi").isNone

#guard (Jwt.parts? ("x" ++ Jwt.lead ++ "abc.def")).isNone

#guard (Jwt.parts? "").isNone

/-- The subject, tenant, `exp` and `nbf` that a payload reads as. -/
meta def read (payload : String) : Option (String × String × UInt64 × Nat) :=
  (Jwt.Payload.read? payload.toUTF8).map fun read =>
    (read.claims.subject, read.claims.tenant.id, read.claims.expires, read.notBefore)

#guard
  read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":4102444800}" ==
    some ("ada", "acme", 4102444800, 0)

#guard
  read
      "{\"iss\":\"i\",\"aud\":\"a\",\"exp\":4102444800,\"nbf\":17,\"iat\":3,\"tenant\":\"acme\",\"sub\":\"ada\",\"x\":[1]}" ==
    some ("ada", "acme", 4102444800, 17)

-- A whole number may be written with an exponent, and the largest `exp` is `2 ^ 64 - 1`.
#guard
  read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":4.1024448e9}" ==
    some ("ada", "acme", 4102444800, 0)

#guard
  read
      "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":18446744073709551615}" ==
    some ("ada", "acme", 18446744073709551615, 0)

#guard
  (read
      "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":18446744073709551616}").isNone

#guard
  (read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":1e30}").isNone

#guard (read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":-1}").isNone

#guard (read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":1.5}").isNone

-- Each of `sub`, `tenant` and `exp` is required, with its type, and a tenant isn't empty.
#guard (read "{\"iss\":\"i\",\"aud\":\"a\",\"tenant\":\"acme\",\"exp\":4102444800}").isNone

#guard (read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"exp\":4102444800}").isNone

#guard (read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\"}").isNone

#guard
  (read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":7,\"tenant\":\"acme\",\"exp\":4102444800}").isNone

#guard
  (read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"\",\"exp\":4102444800}").isNone

#guard
  (read "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":null,\"exp\":4102444800}").isNone

#guard
  (read
      "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":\"4102444800\"}").isNone

/-- The `iss` and `aud` that a payload reads as. -/
meta def named (issuer audience : String) : Option (String × List String) :=
  (Jwt.Payload.read?
        ("{\"iss\":" ++ issuer ++ ",\"aud\":" ++ audience ++
            ",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":4102444800}").toUTF8).map
    fun read => (read.issuer, read.audiences)

-- `aud` is one text or a list of texts, and `iss` is text. Both are required.
#guard named "\"i\"" "\"a\"" == some ("i", ["a"])

#guard named "\"i\"" "[\"a\",\"b\"]" == some ("i", ["a", "b"])

#guard named "\"i\"" "[]" == some ("i", [])

#guard named "\"\"" "\"\"" == some ("", [""])

#guard (named "\"i\"" "[\"a\",7]").isNone

#guard (named "\"i\"" "[[\"a\"]]").isNone

#guard (named "\"i\"" "7").isNone

#guard (named "\"i\"" "null").isNone

#guard (named "7" "\"a\"").isNone

#guard (named "[\"i\"]" "\"a\"").isNone

#guard (read "{\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":4102444800}").isNone

#guard (read "{\"iss\":\"i\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":4102444800}").isNone

-- An `nbf` that isn't a whole number, a repeated name and a payload that isn't an object are
-- refused.
#guard
  (read
      "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"exp\":4102444800,\"nbf\":\"1\"}").isNone

#guard
  (read
      "{\"iss\":\"i\",\"aud\":\"a\",\"sub\":\"ada\",\"tenant\":\"acme\",\"tenant\":\"evil\",\"exp\":4102444800}").isNone

#guard (read "[\"ada\",\"acme\",4102444800]").isNone

#guard (read "").isNone

-- A key prints without its bytes.
#guard (Mac.Key.ofSecret? (.wrap ⟨Array.replicate 48 7⟩)).map (toString ∘ repr) == some "<key>"

#guard (Mac.Key.ofSecret? (.wrap ⟨Array.replicate 47 7⟩)).isNone

#guard (Mac.Root.ofSecret? (.wrap ⟨Array.replicate 48 7⟩)).map (toString ∘ repr) == some "<root>"

#guard (Mac.Root.ofSecret? (.wrap ⟨Array.replicate 47 7⟩)).isNone

/-! Each kind has its own label, and a key of one kind is no key of another. -/

#guard
  ([.accessToken, .session, .cursor, .csrf] : List Mac.Kind).map (·.label) ==
    ["espal/access-token", "espal/session", "espal/cursor", "espal/csrf"]

/--
error: Application type mismatch: The argument
  key
has type
  Mac.Key Mac.Kind.cursor
but is expected to have type
  Mac.Key Mac.Kind.accessToken
in the application
  Jwt.signPayload key
-/
#guard_msgs in
example (key : Mac.Key .cursor) (payload : ByteArray) : String :=
  Jwt.signPayload key payload

/--
error: Type mismatch
  keys
has type
  List (Mac.Key Mac.Kind.session)
but is expected to have type
  List (Mac.Key Mac.Kind.accessToken)
-/
#guard_msgs in
example (keys : List (Mac.Key .session)) : Jwt.Rules :=
  { keys, issuer := "i", audience := "a" }

end JwtTests
