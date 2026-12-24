/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Secret

/-!
# Message authentication codes

`hmacSha384` is HMAC with SHA-384, from RFC 2104. OpenSSL computes it, so Lean sees a function
with no definition, and a theorem that names it holds for every function of its type. No theorem
says that a MAC is hard to forge. That is an assumption about HMAC.

`sameBytes` compares two MACs. Its definition is `a = b`, and the compiled program calls OpenSSL's
`CRYPTO_memcmp`, whose time doesn't depend on where the bytes differ. Lean doesn't check the C
function against the definition.

A `Mac.Key` holds at least 48 bytes, the length RFC 7518 section 3.2 requires for HS384. A short
key is one an attacker can find by trying candidates against one token. The type checks the
length and can't check that the bytes are random, so make a key from a random source and never
from a passphrase.

HMAC has no public key, so Shor's algorithm doesn't apply to it. Grover's algorithm leaves a
search for a random 384-bit key at about `2 ^ 192` steps. SHA-384 is a hash that NIST approves in
FIPS 180-4 and that the NSA's CNSA 2.0 suite names. SHA-256 is outside that suite.

A program that imports this module links with `-Wl,--allow-shlib-undefined`. See the package's
lakefile for the reason.
-/

@[expose] public section

namespace Espal

/-- The HMAC-SHA384 of `message` under `key`, as 48 bytes. -/
@[extern "espal_hmac_sha384"]
opaque hmacSha384 (key message : @& ByteArray) : ByteArray

/-- Whether `a` and `b` hold the same bytes, in a time that depends on their lengths alone. -/
@[extern "espal_bytes_same"]
def sameBytes (a b : @& ByteArray) : Bool :=
  decide (a = b)

/-- The fewest bytes a key may hold. -/
def Mac.minKeySize : Nat :=
  48

/-- A key for `hmacSha384`. -/
structure Mac.Key where
  /-- The key's bytes. -/
  secret : Secret ByteArray
  /-- The key is long enough that trying candidates won't find it. -/
  long : Mac.minKeySize ≤ secret.reveal.size

/-- A key prints as `<key>`. -/
instance : Repr Mac.Key :=
  ⟨fun _ _ => "<key>"⟩

/-- The key that `secret` holds, or `none` when it has fewer than 48 bytes. -/
def Mac.Key.ofSecret? (secret : Secret ByteArray) : Option Mac.Key :=
  if long : Mac.minKeySize ≤ secret.reveal.size then some ⟨secret, long⟩ else none

/-- The MAC of `message` under `key`. -/
def Mac.Key.mac (key : Mac.Key) (message : ByteArray) : ByteArray :=
  hmacSha384 key.secret.reveal message

end Espal
