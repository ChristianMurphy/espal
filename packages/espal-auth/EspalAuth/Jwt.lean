/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalAuth.Base64Url
public import EspalAuth.Mac
public import EspalCore.Guarded
public import Json.Number
public import Json.Parser
public import Json.Printer
public import Json.RoundTrip

/-!
# JSON Web Tokens signed with HS384

A token names who a request is from and whose rows it may touch. `Jwt.sign` writes one, and
`Jwt.verify` reads one against a `Jwt.Rules` and the time in seconds. The rules hold the keys, the
issuer and the audience.

`verify` accepts the tokens of RFC 7519 that carry one exact header, `{"alg":"HS384","typ":"JWT"}`.
It compares the header as text and never reads an algorithm from it. A token that names another
algorithm, or `none`, is refused as malformed, as is one with a `kid` or without `typ`.

The MAC is checked before the payload is parsed, so the JSON parser reads only bytes that a holder
of a key signed. `Jwt.mac_of_verify` shows that every accepted token carries the MAC of its own
header and payload under one of the keys, names the issuer and lists the audience.
`Jwt.expires_of_verify` shows that none is accepted at or after its `exp`. `Jwt.verify_sign` shows
that `verify` reads back what `sign` writes.

A payload needs `iss`, `sub` and `tenant` as text and `exp` as a whole number of seconds below
`2 ^ 64`. Its `aud` is one text or a list of texts, as RFC 7519 allows. `iss` must equal the rules'
issuer, and `aud` must hold the rules' audience. `nbf` is honored when present, and the clock gets
no leeway.

`Jwt.authenticate` is the `Authenticate` a server takes. It reads the bearer token of a request at
the clock's second, and `Jwt.identity_of_authenticate` shows that the identity it gives comes from
a token `verify` accepts.

Several keys let an app replace one. It signs with the new key and lists both until the old
tokens expire.
-/

@[expose] public section

namespace Espal.Jwt

open Json

/-- What a token says about a request. -/
structure Claims where
  /-- Who the request is from, the `sub` claim. -/
  subject : String
  /-- Whose rows the request may touch, the `tenant` claim. -/
  tenant : Tenant
  /-- The second, counted from the Unix epoch, from which the token is refused. The `exp` claim. -/
  expires : UInt64
  deriving Repr

/-- What `verify` holds a token to, and what `sign` writes into one. -/
structure Rules where
  /-- The keys whose MAC `verify` accepts. -/
  keys : List (Mac.Key .accessToken)
  /-- Who signs the tokens, the `iss` claim. -/
  issuer : String
  /-- The service the tokens are for. A token's `aud` claim must hold it. -/
  audience : String

/-- Why `verify` refused a token. -/
inductive Refusal where
  /-- The text isn't the header, a payload and a MAC in base64url. -/
  | malformed
  /-- No key gives the token's MAC. -/
  | forged
  /-- The payload isn't a JSON object with `iss`, `aud`, `sub`, `tenant` and `exp`. -/
  | claims
  /-- The token's `iss` isn't the rules' issuer. -/
  | issuer
  /-- The token's `aud` doesn't hold the rules' audience. -/
  | audience
  /-- The time is before the token's `nbf`. -/
  | early
  /-- The time is at or after the token's `exp`. -/
  | expired
  deriving Repr, DecidableEq

/-- The one header `verify` accepts, `{"alg":"HS384","typ":"JWT"}` in base64url, and the `.` after
it. -/
def lead : String :=
  "eyJhbGciOiJIUzM4NCIsInR5cCI6IkpXVCJ9."

/-- The text a MAC covers, which is the header, a `.` and the payload in base64url. -/
def signingInput (payload : String) : String :=
  lead ++ payload

/-- The token with `payload` as its second part, signed with `key`. -/
def signPayload (key : Mac.Key .accessToken) (payload : ByteArray) : String :=
  let input := signingInput (Base64Url.encode payload)
  input ++ "." ++ Base64Url.encode (key.mac input.toUTF8)

/-- The payload and the MAC of a token, both still in base64url, when it starts with the
header. -/
def parts? (token : String) : Option (String × String) :=
  match lead.toList.isPrefixOf? token.toList with
  | none => none
  | some rest =>
    match rest.dropWhile (· != '.') with
    | '.' :: mac => some (String.ofList (rest.takeWhile (· != '.')), String.ofList mac)
    | _ => none

/-- The payload `sign` writes, which is the rules' issuer and audience and then the claims. -/
def Rules.toJson (rules : Rules) (claims : Claims) : Json :=
  .obj
    #[("iss", .str rules.issuer), ("aud", .str rules.audience), ("sub", .str claims.subject),
      ("tenant", .str claims.tenant.id), ("exp", .num (Number.ofNat claims.expires.toNat))]

/-- The parser's settings for a payload. A payload is read only after its MAC, so the number of
digits has no limit. A repeated name is refused. -/
def config : Config :=
  { maxNumberDigits := none }

/-- A whole number of seconds. Twenty zeros of padding cover every number below `2 ^ 64`. -/
def seconds? : Json → Option Nat
  | .num n => n.toNat? 20
  | _ => none

/-- The audiences of an `aud` claim, which is one text or a list of texts. -/
def audiences? : Json → Option (List String)
  | .str one => some [one]
  | .arr many =>
    many.toList.mapM fun
      | .str one => some one
      | _ => none
  | _ => none

/-- What a payload says. -/
structure Payload where
  /-- The claims. -/
  claims : Claims
  /-- The `iss` claim. -/
  issuer : String
  /-- The `aud` claim. -/
  audiences : List String
  /-- The `nbf` claim, or 0 when the payload has none. -/
  notBefore : Nat

/-- Reads `iss`, `aud`, `sub`, `tenant`, `exp` and `nbf` from an object, and ignores every other
name. -/
def Payload.ofJson? : Json → Option Payload
  | .obj fields =>
    match findLast? fields "sub", findLast? fields "tenant", (findLast? fields "exp").bind seconds?,
      findLast? fields "iss", (findLast? fields "aud").bind audiences? with
    | some (.str subject), some (.str tenant), some expires, some (.str issuer), some audiences =>
      match Tenant.ofString? tenant, (findLast? fields "nbf").elim (some 0) seconds? with
      | some tenant, some notBefore =>
        if expires < UInt64.size then
          some ⟨⟨subject, tenant, .ofNat expires⟩, issuer, audiences, notBefore⟩
        else none
      | _, _ => none
    | _, _, _, _, _ => none
  | _ => none

/-- Reads a payload's bytes as JSON and then as claims. -/
def Payload.read? (payload : ByteArray) : Option Payload :=
  (parseBytes payload config).toOption.bind Payload.ofJson?

/-- A token that carries `claims` with the rules' issuer and audience, signed with `key`. -/
def sign (rules : Rules) (key : Mac.Key .accessToken) (claims : Claims) : String :=
  signPayload key (compress (rules.toJson claims)).toUTF8

/-- The claims of `token` at the time `seconds`, when one of the rules' keys gives its MAC and the
token names the rules' issuer and audience. -/
def verify (rules : Rules) (seconds : Nat) (token : String) : Except Refusal Claims :=
  match parts? token with
  | none => .error .malformed
  | some (payload, mac) =>
    match Base64Url.decode? mac, Base64Url.decode? payload with
    | some macBytes, some payloadBytes =>
      if rules.keys.any fun key => sameBytes (key.mac (signingInput payload).toUTF8) macBytes then
        match Payload.read? payloadBytes with
        | none => .error .claims
        | some read =>
          if read.issuer ≠ rules.issuer then .error .issuer
          else
            if rules.audience ∉ read.audiences then .error .audience
            else
              if seconds < read.notBefore then .error .early
              else if seconds < read.claims.expires.toNat then .ok read.claims else .error .expired
      else .error .forged
    | _, _ => .error .malformed

/-- The `Authenticate` that reads a bearer token against `rules`, at the clock's second. A request
without one bearer token names nobody. A token that `verify` refuses names nobody, and the refusal
is logged without the token. -/
def authenticate (rules : Rules) : Authenticate := fun head =>
  match head.bearer? with
  | none => pure none
  | some token => do
    let clock ← now
    match verify rules (clock / 1000) token with
    | .ok claims =>
      pure (some ⟨claims.tenant, claims.subject⟩)
    | .error refusal =>
      log s!"refused a bearer token: {repr refusal}"
      pure none

/-! ## Lemmas -/

theorem fromUTF8?_toUTF8 (text : String) : String.fromUTF8? text.toUTF8 = some text := by
  simp [String.fromUTF8?, text.isValidUTF8]

theorem isPrefixOf?_append (front rest : List Char) :
    front.isPrefixOf? (front ++ rest) = some rest := by
  induction front with
  | nil => rfl
  | cons c front ih => simp [List.isPrefixOf?, ih]

theorem append_of_isPrefixOf? {front all rest : List Char}
    (found : front.isPrefixOf? all = some rest) : all = front ++ rest := by
  induction front generalizing all with
  | nil =>
    simp only [List.isPrefixOf?, Option.some.injEq] at found
    simp [found]
  | cons c front ih =>
    cases all with
    | nil => simp [List.isPrefixOf?] at found
    | cons d all =>
      simp only [List.isPrefixOf?] at found
      split at found
      · rename_i same
        simp only [_root_.beq_iff_eq] at same
        simp [same, ih found]
      · cases found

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

theorem digit_mem (value : Nat) : Base64Url.digit value ∈ Base64Url.alphabet := by
  unfold Base64Url.digit
  rw [List.getD_eq_getElem?_getD]
  cases h : Base64Url.alphabet[value]? with
  | none => decide
  | some c => exact List.mem_of_getElem? h

theorem encodeList_plain (bytes : List UInt8) : ∀ c ∈ Base64Url.encodeList bytes, c ≠ '.' := by
  have dot : '.' ∉ Base64Url.alphabet := by decide
  have each : ∀ value, Base64Url.digit value ≠ '.' := fun value same => dot (same ▸ digit_mem value)
  induction bytes using Base64Url.encodeList.induct with
  | case1 a b c rest ih =>
    intro d hd
    simp only [Base64Url.encodeList, List.mem_cons] at hd
    rcases hd with rfl | rfl | rfl | rfl | hd
    · exact each _
    · exact each _
    · exact each _
    · exact each _
    · exact ih d hd
  | case2 a b =>
    intro d hd
    simp only [Base64Url.encodeList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact each _
  | case3 a =>
    intro d hd
    simp only [Base64Url.encodeList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact each _
  | case4 => simp [Base64Url.encodeList]

/-- A token splits into the payload and MAC it was joined from. -/
theorem parts?_join (payload : ByteArray) (mac : String) :
    parts? (signingInput (Base64Url.encode payload) ++ "." ++ mac) =
      some (Base64Url.encode payload, mac) := by
  simp only [parts?, signingInput, String.toList_append, List.append_assoc, isPrefixOf?_append,
    Base64Url.encode, String.toList_ofList]
  have dot : ".".toList = ['.'] := rfl
  have split := split_dot _ mac.toList (encodeList_plain payload.data.toList)
  rw [dot, List.singleton_append, split.1, split.2]
  simp

/-- A token that splits is the header, its payload, a `.` and its MAC. -/
theorem join_of_parts? {token payload mac : String} (found : parts? token = some (payload, mac)) :
    token = signingInput payload ++ "." ++ mac := by
  simp only [parts?] at found
  split at found
  · cases found
  · rename_i rest front
    split at found
    · rename_i m split
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      have whole := (List.takeWhile_append_dropWhile (p := (· != '.')) (l := rest)).symm
      rw [split] at whole
      apply String.toList_inj.mp
      simp [signingInput, String.toList_append, append_of_isPrefixOf? front, ← whole]
    · cases found

/-- The exponent of a natural number below `10 ^ 20` is at most 20. -/
theorem exponent_ofNat_le (n : Nat) (small : n < 10 ^ 20) : (Number.ofNat n).exponent ≤ 20 := by
  show (Number.normalize n 0).exponent ≤ 20
  have canonical := Number.canonical_normalize n 0
  have lower : 0 ≤ (Number.normalize n 0).exponent := by
    unfold Number.normalize
    split
    · simp
    · exact Number.le_exponent_normalizeAux n 0
  have value :
    (Number.normalize n 0).mantissa * 10 ^ (Number.normalize n 0).exponent.toNat = n := by
    have same := Number.eqv_normalize n 0
    simp only [Number.Eqv, Number.scaleTo,
      show min (Number.normalize (n : Int) 0).exponent 0 = 0 by omega] at same
    simpa using same
  generalize Number.normalize (n : Int) 0 = x at canonical lower value
  have value : x.mantissa.natAbs * 10 ^ x.exponent.toNat = n := by
    have abs := congrArg Int.natAbs value
    simpa [Int.natAbs_mul, Int.natAbs_pow] using abs
  rcases canonical with digit | ⟨_, zero⟩
  · apply Classical.byContradiction
    intro big
    have pos : 0 < x.mantissa.natAbs := Int.natAbs_pos.mpr fun zero => digit (by simp [zero])
    have power : 10 ^ 21 ≤ 10 ^ x.exponent.toNat := Nat.pow_le_pow_right (by decide) (by omega)
    have least : 10 ^ x.exponent.toNat ≤ n := value ▸ Nat.le_mul_of_pos_left _ pos
    omega
  · omega

theorem seconds?_ofNat (n : Nat) (small : n < 10 ^ 20) :
    seconds? (.num (Number.ofNat n)) = some n :=
  Number.toNat?_ofNat (exponent_ofNat_le n small)

theorem Payload.ofJson?_toJson (rules : Rules) (claims : Claims) :
    Payload.ofJson? (rules.toJson claims) = some ⟨claims, rules.issuer, [rules.audience], 0⟩ := by
  have small : claims.expires.toNat < 10 ^ 20 := Nat.lt_trans claims.expires.toNat_lt (by decide)
  simp [Payload.ofJson?, Rules.toJson, findLast?, audiences?, seconds?_ofNat _ small,
    Tenant.ofString?, claims.tenant.nonempty, claims.expires.toNat_lt]

theorem Payload.read?_toJson (rules : Rules) (claims : Claims) :
    Payload.read? (compress (rules.toJson claims)).toUTF8 =
      some ⟨claims, rules.issuer, [rules.audience], 0⟩ := by
  have parsed : parse (compress (rules.toJson claims)) config = .ok (rules.toJson claims) :=
    parse_compress rfl
      (.inr
        (by
          simp [UniqueKeys, uniqueKeys, uniqueKeysFields, distinctNames_iff, fieldNames,
            Rules.toJson]))
      (fun limit eq => by
        cases eq
        simp [Rules.toJson, depth, depthFields])
      (by
        simp [CanonicalNumbers, canonicalNumbers, canonicalNumbersFields, Rules.toJson,
          Number.ofNat, Number.canonical_ofInt])
  simp only [Payload.read?, parseBytes, Parser.parseBytes, fromUTF8?_toUTF8]
  rw [show Parser.parse (compress (rules.toJson claims)) config = .ok (rules.toJson claims) from
      parsed]
  exact Payload.ofJson?_toJson rules claims

/-- What `verify` checked when it accepts a token. -/
theorem checked_of_verify {rules : Rules} {seconds : Nat} {token : String} {claims : Claims}
    (accepted : verify rules seconds token = .ok claims) :
    ∃ payload mac macBytes payloadBytes read,
      parts? token = some (payload, mac) ∧
        Base64Url.decode? mac = some macBytes ∧
        Base64Url.decode? payload = some payloadBytes ∧
        (rules.keys.any fun key => sameBytes (key.mac (signingInput payload).toUTF8) macBytes) =
          true ∧
        Payload.read? payloadBytes = some read ∧
        read.issuer = rules.issuer ∧
        rules.audience ∈ read.audiences ∧
        seconds < read.claims.expires.toNat ∧ read.claims = claims := by
  unfold verify at accepted
  split at accepted
  · cases accepted
  · rename_i payload mac split
    split at accepted
    · rename_i macBytes payloadBytes macDecoded payloadDecoded
      split at accepted
      · rename_i signed
        split at accepted
        · cases accepted
        · rename_i read found
          split at accepted
          · cases accepted
          · rename_i issued
            split at accepted
            · cases accepted
            · rename_i meant
              split at accepted
              · cases accepted
              · split at accepted
                · rename_i live
                  cases accepted
                  exact
                    ⟨payload, mac, macBytes, payloadBytes, read, split, macDecoded, payloadDecoded,
                      signed, found, Decidable.not_not.mp issued, Decidable.not_not.mp meant, live,
                      rfl⟩
                · cases accepted
      · cases accepted
    · cases accepted

/-! ## Statements -/

/-- `verify` reads back what `sign` writes, with a key on the list and before the token expires. -/
theorem verify_sign (rules : Rules) (key : Mac.Key .accessToken) (claims : Claims) (seconds : Nat)
    (listed : key ∈ rules.keys) (live : seconds < claims.expires.toNat) :
    verify rules seconds (sign rules key claims) = .ok claims := by
  have same : ∀ message, ∃ k, k ∈ rules.keys ∧ sameBytes (k.mac message) (key.mac message) = true :=
    fun _ => ⟨key, listed, by simp [sameBytes]⟩
  have read := Payload.read?_toJson rules claims
  simp only [String.toUTF8_eq_toByteArray] at read
  simp [verify, sign, signPayload, parts?_join, Base64Url.decode?_encode, read, same, live]

/-- No token is accepted at or after its `exp`. -/
theorem expires_of_verify {rules : Rules} {seconds : Nat} {token : String} {claims : Claims}
    (accepted : verify rules seconds token = .ok claims) : seconds < claims.expires.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, live, rfl⟩ := checked_of_verify accepted
  exact live

/-- An accepted token is `signPayload` of some payload under a listed key. That payload reads as
the token's claims, names the rules' issuer and lists the rules' audience. So the token carries the
MAC of its own header and payload. -/
theorem mac_of_verify {rules : Rules} {seconds : Nat} {token : String} {claims : Claims}
    (accepted : verify rules seconds token = .ok claims) :
    ∃ key ∈ rules.keys,
      ∃ payload : ByteArray,
        ∃ read : Payload,
          token = signPayload key payload ∧
            Payload.read? payload = some read ∧
            read.claims = claims ∧
            read.issuer = rules.issuer ∧ rules.audience ∈ read.audiences := by
  obtain
    ⟨payload, mac, macBytes, payloadBytes, read, split, macDecoded, payloadDecoded, signed, found,
      issued, meant, _, rfl⟩ :=
    checked_of_verify accepted
  obtain ⟨key, listed, same⟩ := List.any_eq_true.mp signed
  simp only [sameBytes, decide_eq_true_eq] at same
  refine ⟨key, listed, payloadBytes, read, ?_, found, rfl, issued, meant⟩
  rw [join_of_parts? split, signPayload, Base64Url.encode_of_decode? payloadDecoded, same,
    Base64Url.encode_of_decode? macDecoded]

/-- An identity from `authenticate` comes from a bearer token that `verify` accepts at the clock's
second, and holds that token's tenant and subject. -/
theorem identity_of_authenticate (rules : Rules) (head : Head) (world after : World)
    (identity : Identity)
    (accepted : (authenticate rules head).eval world = (some identity, after)) :
    ∃ token claims,
      head.bearer? = some token ∧
        verify rules (world.clock / 1000) token = .ok claims ∧
        identity = ⟨claims.tenant, claims.subject⟩ := by
  unfold authenticate at accepted
  split at accepted
  · simp at accepted
  · rename_i token sent
    simp only [Eff.eval_bind, Eff.eval_now] at accepted
    split at accepted
    · rename_i claims verified
      simp only [Eff.eval_pure, Prod.mk.injEq, Option.some.injEq] at accepted
      exact ⟨token, claims, sent, verified, accepted.1.symm⟩
    · simp [Eff.eval_bind] at accepted

end Espal.Jwt
