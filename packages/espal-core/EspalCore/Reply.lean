/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Effect
public import EspalCore.Paging
public import EspalCore.Query

/-!
# Replies and endpoints

A `Reply` is a response before it reaches the server: a status, a content type, bytes and any
other headers. An `Endpoint` is what a route does once its path matched. It answers from the
request's query and its head, and some endpoints need the request body as well. The `api` command wraps each
handler into an `Endpoint`, so one table holds handlers with different result and body types.

`ToReply` says how a value becomes a reply, and `FromBody` says how a request body becomes a
handler's argument. `Text` is a string sent as plain text.

An endpoint answers with a program, an `Eff Reply`, so a handler may read the clock, draw random
numbers and log. `ToAnswer` turns a handler's result into that program. A plain value answers with
its reply, and an `Eff` or an `ExceptT` over `Eff` runs first and then answers with its result's
reply.

`FromBody` also names the media type it reads. A request whose `Content-Type` names another type,
or none, gets `415`, and the body is never decoded. A browser can't send `application/json` to
another site without a preflight request, so a form on another site can't post to a JSON route.
-/

@[expose] public section

namespace Espal

universe u

/-- A response before it reaches the server. -/
structure Reply where
  /-- The HTTP status code. -/
  status : UInt16
  /-- The value of the `Content-Type` header. -/
  contentType : String
  /-- The bytes of the body. -/
  body : ByteArray
  /-- Any other headers, as names and values. -/
  headers : List (String × String) := []
  deriving Inhabited

/-- `reply` with its status and headers and no body, which is the answer to a `HEAD` request. -/
def Reply.withoutBody (reply : Reply) : Reply :=
  { reply with body := ByteArray.empty }

/-- The parts of a request's headers that an endpoint reads. -/
structure Head where
  /-- The value of the `Content-Type` header. -/
  contentType : Option String := none
  /-- Every value of the `Idempotency-Key` header, in the order the request sent them. -/
  idempotencyKeys : List String := []
  /-- Every value of the `If-Match` header, in the order the request sent them. -/
  ifMatch : List String := []
  /-- Every value of the `If-None-Match` header, in the order the request sent them. -/
  ifNoneMatch : List String := []
  /-- Every value of the `Authorization` header, in the order the request sent them. -/
  authorization : List String := []
  deriving Inhabited, Repr

/-- What a route does once its path matched. -/
inductive Endpoint where
  /-- The route answers from the query and the head, without reading the request body. -/
  | noBody (run : Query → Head → Eff Reply)
  /-- The route answers from the query, the head and the bytes of a request body of type
  `mediaType`. -/
  | withBody (mediaType : String) (run : Query → Head → ByteArray → Eff Reply)
  /-- The route answers a page of a list. It also gets the server's `Pager`, or `none` when the
  server has none. -/
  | paged (run : Option Pager → Query → Head → Eff Reply)

/-- How a handler's result becomes a reply. -/
class ToReply (α : Type) where
  /-- The reply for `a`. -/
  toReply : α → Reply

/-- How a request body becomes a handler's argument, or the reply that refuses it. -/
class FromBody (β : Type) where
  /-- The media type that the body must declare, such as `application/json`, in lower case. -/
  mediaType : String
  /-- The value in `body`, or the reply for a body that doesn't hold one. -/
  fromBody : ByteArray → Except Reply β

export ToReply (toReply)
export FromBody (fromBody)

/-- How a handler's result becomes the program that answers the request. -/
class ToAnswer (ρ : Type u) where
  /-- The program that answers with `result`. -/
  answer : ρ → Eff Reply

/-- A plain value answers with its reply. -/
instance (priority := low) {α : Type} [ToReply α] : ToAnswer α :=
  ⟨fun value => pure (toReply value)⟩

/-- A program runs, and its result answers with its reply. -/
instance {α : Type} [ToReply α] : ToAnswer (Eff α) :=
  ⟨fun program => toReply <$> program⟩

/-- A program that can fail runs, and its value or its error answers with its reply. -/
instance {ε α : Type} [ToReply ε] [ToReply α] : ToAnswer (ExceptT ε Eff α) :=
  ⟨fun program => do
    match ← program.run with
    | .ok value =>
      pure (toReply value)
    | .error error =>
      pure (toReply error)⟩

instance : ToReply Reply :=
  ⟨id⟩

/-- A string that travels as plain text. -/
structure Text where
  /-- The text. -/
  text : String
  deriving Inhabited, BEq, DecidableEq, Repr

instance : Coe String Text :=
  ⟨Text.mk⟩

/-- Text answers `200 OK` with a plain-text body. -/
instance : ToReply Text :=
  ⟨fun t => ⟨200, "text/plain; charset=utf-8", t.text.toUTF8, []⟩⟩

/-- The `413` reply for a request body over the server's limit, as an RFC 9457 problem. -/
def Reply.tooLarge : Reply :=
  ⟨413, "application/problem+json",
    "{\"type\":\"/problems/body-too-large\",\"title\":\"The request body is too large\",\"status\":413}".toUTF8,
    []⟩

/-- The `500` reply for a request the server failed to answer, as an RFC 9457 problem. It says
nothing about the cause. -/
def Reply.internalError : Reply :=
  ⟨500, "application/problem+json",
    "{\"type\":\"/problems/internal\",\"title\":\"The server failed to answer\",\"status\":500}".toUTF8,
    []⟩

/-- The `401` reply for a request that names no member, as an RFC 9457 problem. It gives no
reason, so a caller can't tell an expired token from a forged one. The `WWW-Authenticate` header
names the `Bearer` scheme, as RFC 9110 requires of a `401`. -/
def Reply.unauthorized : Reply :=
  ⟨401, "application/problem+json",
    "{\"type\":\"/problems/unauthorized\",\"title\":\"The request names no member\",\"status\":401}".toUTF8,
    [("www-authenticate", "Bearer")]⟩

/-- The token of a request that sends one `Authorization` header with the `Bearer` scheme. The
scheme's letter case makes no difference, as RFC 9110 says, and one space follows it. The token is
the rest of the value, unchanged. -/
def Head.bearer? (head : Head) : Option String :=
  match head.authorization with
  | [value] =>
    let chars := value.toList
    if (String.ofList (chars.take 7)).toLower == "bearer " then some (String.ofList (chars.drop 7))
    else none
  | _ => none

/-- `s` as a JSON string, with its quotes. -/
def jsonString (s : String) : String :=
  let hex (n : Nat) : Char := if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x61 + n - 10)
  let body :=
    s.foldl (init := "") fun acc c =>
      if c == '"' then acc ++ "\\\""
      else
        if c == '\\' then acc ++ "\\\\"
        else
          if c.toNat < 0x20 then
            (acc ++ "\\u00").push (hex (c.toNat / 16)) |>.push (hex (c.toNat % 16))
          else acc.push c
  "\"" ++ body ++ "\""

/-- The `400` reply for a query parameter that is missing or malformed, as an RFC 9457 problem. -/
def Reply.badQuery (parameter detail : String) : Reply :=
  ⟨400, "application/problem+json",
    ("{\"type\":\"/problems/query\",\"title\":\"A query parameter is invalid\",\"status\":400,\"parameter\":" ++
        jsonString parameter ++
        ",\"detail\":" ++
        jsonString detail ++
        "}").toUTF8,
    []⟩

/-- The `400` reply for a request target with a path segment or query pair that isn't valid UTF-8
once percent-decoded, as an RFC 9457 problem. -/
def Reply.badTarget : Reply :=
  ⟨400, "application/problem+json",
    "{\"type\":\"/problems/target\",\"title\":\"The request target can't be decoded\",\"status\":400,\"detail\":\"A path segment or query pair isn't valid UTF-8 once percent-decoded.\"}".toUTF8,
    []⟩

/-- The `400` reply for a cursor that can't be used, as an RFC 9457 problem. It gives no reason,
so a caller can't tell an expired cursor from a forged one. -/
def Reply.badCursor : Reply :=
  ⟨400, "application/problem+json",
    "{\"type\":\"/problems/cursor\",\"title\":\"The cursor can't be used\",\"status\":400,\"detail\":\"Start the list again without a cursor.\"}".toUTF8,
    []⟩

/-- The `400` reply for a request header that is missing or malformed, as an RFC 9457 problem. -/
def Reply.badHeader (header detail : String) : Reply :=
  ⟨400, "application/problem+json",
    ("{\"type\":\"/problems/header\",\"title\":\"A request header is invalid\",\"status\":400,\"header\":" ++
        jsonString header ++
        ",\"detail\":" ++
        jsonString detail ++
        "}").toUTF8,
    []⟩

/-- The `405` reply for a path that answers only the methods in `allow`, as an RFC 9457 problem.
The `Allow` header lists them. -/
def Reply.methodNotAllowed (allow : List String) : Reply :=
  ⟨405, "application/problem+json",
    "{\"type\":\"/problems/method-not-allowed\",\"title\":\"The method is not allowed for this path\",\"status\":405}".toUTF8,
    [("allow", ", ".intercalate allow)]⟩

/-- The `204` reply to an `OPTIONS` request for a path that answers the methods in `allow`. The
`Allow` header lists them. An empty content type means the response declares none. -/
def Reply.options (allow : List String) : Reply :=
  ⟨204, "", ByteArray.empty, [("allow", ", ".intercalate allow)]⟩

/-- The `415` reply for a body that doesn't declare `mediaType`, as an RFC 9457 problem. The
`Accept-Post` header names the type. -/
def Reply.unsupportedMedia (mediaType : String) : Reply :=
  ⟨415, "application/problem+json",
    "{\"type\":\"/problems/unsupported-media-type\",\"title\":\"The request body has an unsupported media type\",\"status\":415}".toUTF8,
    [("accept-post", mediaType)]⟩

/-- Whether a `Content-Type` header names `mediaType`. Letter case, parameters such as `charset`
and spaces around the type make no difference. A missing header names no type. -/
def declaresMedia (mediaType : String) (contentType : Option String) : Bool :=
  match contentType with
  | none => false
  | some value => ((value.splitOn ";").headD "").trimAscii.toString.toLower == mediaType

/-- Reads the query parameter `name` and answers with `next`'s reply. A parameter that
`fromQuery` refuses gets the `400` problem, and `next` doesn't run. -/
def withQuery {α : Type} [FromQuery α] (query : Query) (name : String) (next : α → Eff Reply) :
    Eff Reply :=
  match fromQuery (query.first? name) with
  | .ok value => next value
  | .error detail => pure (.badQuery name detail)

/-- Reads the request body and answers with `next`'s reply. A body that `fromBody` refuses gets
its reply, and `next` doesn't run. -/
def withBytes {β : Type} [FromBody β] (bytes : ByteArray) (next : β → Eff Reply) : Eff Reply :=
  match fromBody bytes with
  | .ok body => next body
  | .error reply => pure reply

/-- The key that a request sent under `scope`, from the values of its `Idempotency-Key` header.
The one value is the key's text, unchanged, so a quoted and a bare spelling are two keys. A
request with no value, with more than one, or with a value that is empty or longer than 255 bytes
gets the `400` problem. -/
def IdempotencyKey.ofHeader (scope : String) (values : List String) : Except Reply IdempotencyKey :=
  match values with
  | [] => .error (.badHeader "idempotency-key" "The header is missing.")
  | [text] =>
    match IdempotencyKey.ofString? scope text with
    | some key => .ok key
    | none => .error (.badHeader "idempotency-key" "The key must take 1 to 255 bytes.")
  | _ :: _ :: _ => .error (.badHeader "idempotency-key" "The header appears more than once.")

/-- `ofHeader` accepts exactly one value, and the key holds that value under `scope`. -/
theorem IdempotencyKey.ofHeader_eq_ok (scope : String) (values : List String)
    (key : IdempotencyKey) :
    IdempotencyKey.ofHeader scope values = .ok key ↔ key.scope = scope ∧ values = [key.key] := by
  obtain ⟨_, text, fits⟩ := key
  match values with
  | [] | _ :: _ :: _ => simp [IdempotencyKey.ofHeader]
  | [value] =>
    simp only [IdempotencyKey.ofHeader, IdempotencyKey.ofString?]
    by_cases h : 0 < value.utf8ByteSize ∧ value.utf8ByteSize ≤ 255
    · simp only [h, and_self, dite_true, Except.ok.injEq, IdempotencyKey.mk.injEq, List.cons.injEq,
        and_true]
      exact ⟨fun ⟨hs, hk⟩ => ⟨hs.symm, hk⟩, fun ⟨hs, hk⟩ => ⟨hs.symm, hk⟩⟩
    · simp only [h, dite_false, reduceCtorEq, List.cons.injEq, and_true, false_iff]
      rintro ⟨_, rfl⟩
      exact h fits

/-- Reads the request's idempotency key under `scope` and answers with `next`'s reply. A request
that `IdempotencyKey.ofHeader` refuses gets its reply, and `next` doesn't run. -/
def withKey (scope : String) (head : Head) (next : IdempotencyKey → Eff Reply) : Eff Reply :=
  match IdempotencyKey.ofHeader scope head.idempotencyKeys with
  | .ok key => next key
  | .error reply => pure reply

theorem withKey_ok (scope : String) (head : Head) (next : IdempotencyKey → Eff Reply)
    (key : IdempotencyKey) (h : IdempotencyKey.ofHeader scope head.idempotencyKeys = .ok key) :
    withKey scope head next = next key := by simp [withKey, h]

theorem withKey_error (scope : String) (head : Head) (next : IdempotencyKey → Eff Reply)
    (reply : Reply) (h : IdempotencyKey.ofHeader scope head.idempotencyKeys = .error reply) :
    withKey scope head next = pure reply := by simp [withKey, h]

/-- The endpoint of a handler that takes no query parameter and no body. -/
def Endpoint.ofValue {ρ : Type u} [ToAnswer ρ] (result : ρ) : Endpoint :=
  .noBody fun _ _ => ToAnswer.answer result

/-- The endpoint of a handler that takes a body and no query parameter. A body that `fromBody`
refuses gets its reply, and the handler doesn't run. -/
def Endpoint.ofBody {β : Type} {ρ : Type u} [FromBody β] [ToAnswer ρ] (handler : β → ρ) :
    Endpoint :=
  .withBody (FromBody.mediaType β) fun _ _ bytes =>
    withBytes bytes fun body => ToAnswer.answer (handler body)

/-- The endpoint of a handler that takes a body with query parameters or a header. `run` gets the
query, the head and a function that decodes the body, so it can check the others first. -/
def Endpoint.ofQueryBody {β : Type} [FromBody β]
    (run : Query → Head → ((β → Eff Reply) → Eff Reply) → Eff Reply) : Endpoint :=
  .withBody (FromBody.mediaType β) fun query head bytes => run query head (withBytes bytes)

/-- The `415` reply, if `endpoint` takes a body and `contentType` doesn't declare its media
type. The server checks this before it reads the body. -/
def Endpoint.refusal? (endpoint : Endpoint) (contentType : Option String) : Option Reply :=
  match endpoint with
  | .noBody _ | .paged _ => none
  | .withBody mediaType _ =>
    if declaresMedia mediaType contentType then none else some (.unsupportedMedia mediaType)

/-- The program that answers a request with the given query, head and body. A refusal answers at
once, and the endpoint's own program doesn't run. -/
def Endpoint.reply (endpoint : Endpoint) (query : Query) (head : Head) (body : ByteArray) :
    Eff Reply :=
  match endpoint.refusal? head.contentType, endpoint with
  | some refusal, _ => pure refusal
  | none, .noBody run => run query head
  | none, .withBody _ run => run query head body
  | none, .paged run => run none query head

/-- `reply` on a server whose pager is `pager`. Only a paged endpoint reads it. -/
def Endpoint.replyWith (endpoint : Endpoint) (pager : Option Pager) (query : Query) (head : Head)
    (body : ByteArray) : Eff Reply :=
  match endpoint with
  | .paged run => run pager query head
  | endpoint => endpoint.reply query head body

/-- With no pager, `replyWith` is `reply`. -/
@[simp]
theorem Endpoint.replyWith_none (endpoint : Endpoint) (query : Query) (head : Head)
    (body : ByteArray) :
    endpoint.replyWith none query head body = endpoint.reply query head body := by
  cases endpoint <;> rfl

/-- An endpoint that isn't paged answers the same under every pager. -/
@[simp]
theorem Endpoint.replyWith_noBody (run : Query → Head → Eff Reply) (pager : Option Pager)
    (query : Query) (head : Head) (body : ByteArray) :
    (Endpoint.noBody run).replyWith pager query head body = run query head :=
  rfl

@[simp]
theorem Endpoint.replyWith_withBody (mediaType : String)
    (run : Query → Head → ByteArray → Eff Reply) (pager : Option Pager) (query : Query)
    (head : Head) (body : ByteArray) :
    (Endpoint.withBody mediaType run).replyWith pager query head body =
      (Endpoint.withBody mediaType run).reply query head body :=
  rfl

@[simp]
theorem Endpoint.replyWith_paged (run : Option Pager → Query → Head → Eff Reply)
    (pager : Option Pager) (query : Query) (head : Head) (body : ByteArray) :
    (Endpoint.paged run).replyWith pager query head body = run pager query head :=
  rfl

@[simp]
theorem Endpoint.reply_noBody (run : Query → Head → Eff Reply) (query : Query) (head : Head)
    (body : ByteArray) : (Endpoint.noBody run).reply query head body = run query head :=
  rfl

@[simp]
theorem Endpoint.reply_withBody (mediaType : String) (run : Query → Head → ByteArray → Eff Reply)
    (query : Query) (head : Head) (body : ByteArray) :
    (Endpoint.withBody mediaType run).reply query head body =
      if declaresMedia mediaType head.contentType then run query head body
      else pure (.unsupportedMedia mediaType) := by
  simp only [Endpoint.reply, Endpoint.refusal?]
  split <;> simp_all

end Espal
