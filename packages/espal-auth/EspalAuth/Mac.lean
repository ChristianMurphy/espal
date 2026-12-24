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

A `Mac.Key kind` signs values of one kind, so a key for cursors can't check an access token. An
app keeps one `Mac.Root`, and `Mac.Root.key?` derives each kind's key from it with `kbkdfSha384`.
That is the counter-mode KDF of NIST SP 800-108 with HMAC-SHA384, which NIST SP 800-133 names for
deriving a key from a stored key. OpenSSL computes it, so no theorem says two kinds get different
keys. `Mac.Kind.label_injective` shows that their labels differ, which SP 800-108 section 6.5
requires.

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

/-- The key that `root` gives for `label`, as 48 bytes. It is the counter-mode KDF of NIST
SP 800-108 with HMAC-SHA384, and the label is the KDF's `Label`. An empty root gives no bytes. -/
@[extern "espal_kbkdf_sha384"]
opaque kbkdfSha384 (root label : @& ByteArray) : ByteArray

/-- The fewest bytes a key may hold. -/
def Mac.minKeySize : Nat :=
  48

/-- What a key signs. A key of one kind is no key of another, so a value signed as one kind
can't pass as another. -/
inductive Mac.Kind where
  /-- A JSON Web Token that names who a request is from. -/
  | accessToken
  /-- A session cookie. -/
  | session
  /-- A pagination cursor. -/
  | cursor
  /-- A token that ties a form to a session, against cross-site request forgery. -/
  | csrf
  deriving DecidableEq, Repr

/-- The label that derives a key of this kind from a root. -/
def Mac.Kind.label : Mac.Kind → String
  | .accessToken => "espal/access-token"
  | .session => "espal/session"
  | .cursor => "espal/cursor"
  | .csrf => "espal/csrf"

/-- Two kinds with one label are one kind, so no two kinds derive their keys from the same
input. NIST SP 800-108 section 6.5 requires that of the labels. -/
theorem Mac.Kind.label_injective (first second : Mac.Kind) (same : first.label = second.label) :
    first = second := by
  cases first <;> cases second <;>
    first
    | rfl
    | exact absurd same (by decide)

/-- A key for `hmacSha384` that signs values of one kind. -/
structure Mac.Key (kind : Mac.Kind) where
  /-- The key's bytes. -/
  secret : Secret ByteArray
  /-- The key is long enough that trying candidates won't find it. -/
  long : Mac.minKeySize ≤ secret.reveal.size

/-- A key prints as `<key>`. -/
instance (kind : Mac.Kind) : Repr (Mac.Key kind) :=
  ⟨fun _ _ => "<key>"⟩

/-- The access-token key that `secret` holds, or `none` when it has fewer than 48 bytes. It is
for tokens that another system signs with a shared secret. No other kind takes a raw secret. -/
def Mac.Key.ofSecret? (secret : Secret ByteArray) : Option (Mac.Key .accessToken) :=
  if long : Mac.minKeySize ≤ secret.reveal.size then some ⟨secret, long⟩ else none

/-- The MAC of `message` under `key`. -/
def Mac.Key.mac {kind : Mac.Kind} (key : Mac.Key kind) (message : ByteArray) : ByteArray :=
  hmacSha384 key.secret.reveal message

/-- A secret that an app keeps, from which the key of each kind derives. -/
structure Mac.Root where
  /-- The root's bytes. -/
  secret : Secret ByteArray
  /-- The root is long enough that trying candidates won't find it. -/
  long : Mac.minKeySize ≤ secret.reveal.size

/-- A root prints as `<root>`. -/
instance : Repr Mac.Root :=
  ⟨fun _ _ => "<root>"⟩

/-- The root that `secret` holds, or `none` when it has fewer than 48 bytes. -/
def Mac.Root.ofSecret? (secret : Secret ByteArray) : Option Mac.Root :=
  if long : Mac.minKeySize ≤ secret.reveal.size then some ⟨secret, long⟩ else none

/-- The key of `kind` that `root` gives. `kbkdfSha384` has no definition in Lean, so the length
of its result is checked here, and `none` would mean the C binding returned another length. -/
def Mac.Root.key? (root : Mac.Root) (kind : Mac.Kind) : Option (Mac.Key kind) :=
  let secret : Secret ByteArray := .wrap (kbkdfSha384 root.secret.reveal kind.label.toUTF8)
  if long : Mac.minKeySize ≤ secret.reveal.size then some ⟨secret, long⟩ else none

/-- The keys of `kind` that `roots` give, in the order of the roots. An app that replaces its root
lists the new one first and keeps the old one until what it signed has expired. -/
def Mac.keys (roots : List Mac.Root) (kind : Mac.Kind) : List (Mac.Key kind) :=
  roots.filterMap (·.key? kind)

end Espal
