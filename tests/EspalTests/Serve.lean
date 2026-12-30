module

import EspalHttp
meta import EspalHttp
import EspalJson
meta import EspalJson

/-!
Tests for `Api.toHandler` in `EspalHttp.Serve`. A request reaches the handler its route names, with
its captures, its query parameters and its body. Any other request gets `404 Not Found`, a body that doesn't decode gets
its problem, and a body over the limit gets `413`. A handler's statements go to the database
function the server was given, and a failing run gets `500`. A known path under another method gets `405`,
and a body that doesn't declare JSON gets `415`. An `Idempotency-Key` header reaches a handler that takes a key, whatever
the letter case of its name, and a request with no such header or with two gets `400`. `If-None-Match` lines reach a `GET` row's check and a handler that takes an `IfAbsent`. `If-Match` lines reach a handler that takes an `IfMatch`
as one list, and a request without the header gets `428`.
-/

open Espal Routing Std Async Http

structure Note where
  text : String
  deriving Json

def plaintext (_ : Public) : Text :=
  "Hello, World!"

def showUser (_ : Public) (id : Nat) : Text :=
  s!"user {id}"

def echo (_ : Public) (note : Note) : Note :=
  note

def rows (_ : Public) (queries : Clamp 1 500) (label : Option String) : Text :=
  s!"{queries.val} rows {label}"

def clock (_ : Public) : Handler Text := do
  let t ← now
  return s!"{t}"

@[budget 1]
def userCount (_ : Public) : Handler Text := do
  let rows ← query ⟨"select count(*) from users", #[]⟩
  return s!"{rows.size} rows"

def keyed (_ : Public) (key : IdempotencyKey) : Text :=
  s!"{key.scope} {key.key}"

def guarded (_ : Public) (allowed : IfMatch) : Text :=
  allowed.param

def tagged (_ : Public) : Tagged Text :=
  ⟨⟨7⟩, "seven"⟩

def fresh (_ : Public) (_ : IfAbsent) : Text :=
  "fresh"

api Bench where
  POST "/guarded" => guarded
  GET "/tagged" => tagged
  POST "/fresh" => fresh
  POST "/keyed" => keyed
  GET "/count" => userCount
  GET "/clock" => clock
  GET "/plaintext" => plaintext
  GET "/users/:id" => showUser
  POST "/notes" => echo
  GET "/queries" => rows

/-- The status, text body and `header` value that `Bench.toHandler` answers `request` with, reading
at most 64 bytes of a request body. -/
def answerWith (header : String) (request : Request Body.Stream) :
    IO (Status × String × Option String) :=
  Async.block <|
    ContextAsync.run do
      let response ← (Bench.toHandler (maxBody := 64)).onRequest request
      let text ←
        match ← response.body.recv with
        | some chunk =>
          pure ((String.fromUTF8? chunk.data).getD "")
        | none =>
          pure ""
      let value := (Header.Name.ofString? header).bind response.line.headers.get?
      return (response.line.status, text, value.map (·.value))

/-- The status and text body that `Bench.toHandler` answers `request` with. -/
def answer (request : Request Body.Stream) : IO (Status × String) := do
  let (status, text, _) ← answerWith "allow" request
  return (status, text)

/-- The request target `target`, or an error that names it. -/
def parseTarget (target : String) : IO RequestTarget :=
  match RequestTarget.parse? target with
  | some uri => pure uri
  | none => throw (IO.userError s!"test target {target.quote} is not a valid request target")

/-- What a `GET` for `target` is answered with. -/
def get (target : String) : IO (Status × String) := do
  let uri ← parseTarget target
  let body ← Async.block Body.empty
  answer ((Request.get uri).body body)

/-- A `POST` of `content` to `target`, declaring `contentType` if there is one. -/
def postRequest (target content : String) (contentType : Option String) :
    IO (Request Body.Stream) := do
  let uri ← parseTarget target
  let body ← Async.block (Body.fromBytes content.toUTF8)
  let builder := Request.post uri
  return ((contentType.bind (builder.header? "content-type")).getD builder).body body

/-- What a `POST` of the JSON `content` to `target` is answered with. -/
def post (target content : String) : IO (Status × String) := do
  answer (← postRequest target content (some "application/json"))

/-- Fails with `label` unless `ok`. -/
def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do
    throw (IO.userError label)

#eval
  show IO Unit from do
    for (target, status, text) in
      [("/plaintext", Status.ok, "Hello, World!"), ("/users/7", .ok, "user 7"),
        ("/users/new", .notFound, "Not Found"), ("/nope", .notFound, "Not Found"),
        ("/queries?queries=20", .ok, "20 rows none"), ("/queries", .ok, "1 rows none"),
        ("/queries?queries=900&label=a%20b", .ok, "500 rows (some (a b))"),
        ("/queries?label", .ok, "1 rows (some )")] do
      let result ← get target
      check s!"{target} should get {repr (status, text)}, got {repr result}"
          (result == (status, text))

/-! A path that ends in a slash after a segment gets `404`, with no `Allow`, for any method. -/

#eval
  show IO Unit from do
    for target in ["/plaintext/", "/users/7/", "/queries/?queries=2"] do
      let result ← get target
      check s!"{target} should get 404, got {repr result}" (result == (.notFound, "Not Found"))
    let result ←
      answerWith "allow" (← postRequest "/notes/" "{\"text\":\"hi\"}" (some "application/json"))
    check s!"POST /notes/ should get 404 without Allow, got {repr result}"
        (result == (.notFound, "Not Found", none))

/-!
A target with a path segment or a query pair that isn't valid UTF-8 once decoded gets `400`. A
`%25ff` decodes to the text `%ff`, and is answered as any other path.
-/

#eval
  show IO Unit from do
    let problem := (String.fromUTF8? Reply.badTarget.body).getD ""
    check "the problem names the target" ((problem.splitOn "/problems/target").length == 2)
    for target in
      ["/%ff", "/users/%ff", "/users/%c0%af", "/plaintext?x=%ff", "/queries?queries=2&label=%FF",
        "/queries?label=%ff&label=a", "/queries?%ff=1", "/nope?x=%ff"] do
      let result ← get target
      check s!"{target} should get 400, got {repr result}" (result == (.badRequest, problem))
    for (target, status, text) in
      [("/%25ff", Status.notFound, "Not Found"), ("/queries?label=%25ff", .ok, "1 rows (some %ff)"),
        ("/queries?label=%C3%A9", .ok, "1 rows (some é)"),
        ("/queries?label", .ok, "1 rows (some )")] do
      let result ← get target
      check s!"{target} should get {repr (status, text)}, got {repr result}"
          (result == (status, text))

#eval
  show IO Unit from do
    let malformed :=
      "{\"type\":\"/problems/malformed-json\",\"title\":\"The request body is not valid JSON\",\
        \"status\":400}"
    let tooLarge :=
      "{\"type\":\"/problems/body-too-large\",\"title\":\"The request body is too large\",\
        \"status\":413}"
    for (content, status, text) in
      [("{\"text\":\"hi\"}", Status.ok, "{\"text\":\"hi\"}"),
        ("{\"text\":", .badRequest, malformed),
        ("{\"text\":\"" ++ String.ofList (List.replicate 80 'a') ++ "\"}", .payloadTooLarge,
          tooLarge)] do
      let result ← post "/notes" content
      check s!"POST {content} should get {repr (status, text)}, got {repr result}"
          (result == (status, text))
    let (status, text) ← post "/notes" "{\"text\":3}"
    check s!"a body of the wrong type should get 422, got {repr (status, text)}"
        (status == .unprocessableEntity && (text.splitOn "#/text").length == 2)

#eval
  show IO Unit from do
    let problem :=
      "{\"type\":\"/problems/method-not-allowed\",\
        \"title\":\"The method is not allowed for this path\",\"status\":405}"
    let uri ← parseTarget "/notes"
    let body ← Async.block Body.empty
    let result ← answerWith "allow" ((Request.get uri).body body)
    check s!"GET /notes should get 405 with Allow: POST, got {repr result}"
        (result == (.methodNotAllowed, problem, some "POST"))
    let result ← answerWith "allow" (← postRequest "/users/7" "" none)
    check s!"POST /users/7 should get 405 with Allow: GET, got {repr result}"
        (result == (.methodNotAllowed, problem, some "GET"))
    let result ← answerWith "allow" (← postRequest "/nope" "" none)
    check s!"POST /nope should get 404 without Allow, got {repr result}"
        (result == (.notFound, "Not Found", none))

#eval
  show IO Unit from do
    let problem :=
      "{\"type\":\"/problems/unsupported-media-type\",\
        \"title\":\"The request body has an unsupported media type\",\"status\":415}"
    for contentType in [none, some "text/plain", some "application/x-www-form-urlencoded"] do
      let result ← answerWith "accept-post" (← postRequest "/notes" "{\"text\":\"hi\"}" contentType)
      check s!"a body declared as {repr contentType} should get 415, got {repr result}"
          (result == (.unsupportedMediaType, problem, some "application/json"))
    let result ←
      answer (← postRequest "/notes" "{\"text\":\"hi\"}" (some "application/json; charset=utf-8"))
    check s!"a JSON body with a charset should get 200, got {repr result}" (result.1 == .ok)
    let oversized := "{\"text\":\"" ++ String.ofList (List.replicate 80 'a') ++ "\"}"
    let result ← answer (← postRequest "/notes" oversized (some "text/plain"))
    check s!"an oversized body of the wrong type should get 415, got {repr result}"
        (result.1 == .unsupportedMediaType)

/-! The server answers an effectful handler from the machine's own clock. -/

#eval
  show IO Unit from do
    let (status, text) ← get "/clock"
    check s!"GET /clock should get a current timestamp, got {repr (status, text)}"
        (status == .ok && (text.toNat?.getD 0) > 1700000000000)

/-! A statement goes to the server's database function. With none configured the run fails, and
the request gets `500` with no detail about the cause. -/

#eval
  show IO Unit from do
    let uri ← parseTarget "/count"
    let body ← Async.block Body.empty
    let seen ← IO.mkRef ([] : List Statement)
    let record (s : Statement) : Async Answer := do
      seen.modify (· ++ [s])
      return .ok #[#[some "3"]]
    let database : Database :=
      { query := record, statement := record, atomically := fun _ => return .ok [] }
    let response ←
      Async.block <|
          ContextAsync.run do
            let response ←
              (Bench.toHandler (database := fun _ => database)).onRequest
                  ((Request.get uri).body body)
            let text ←
              match ← response.body.recv with
              | some chunk =>
                pure ((String.fromUTF8? chunk.data).getD "")
              | none =>
                pure ""
            return (response.line.status, text)
    check s!"GET /count with a database should get 1 rows, got {repr response}"
        (response == (.ok, "1 rows"))
    check s!"the database should see one statement, saw {repr (← seen.get)}"
        ((← seen.get) == [⟨"select count(*) from users", #[]⟩])
    let (status, text) ← get "/count"
    check s!"GET /count with no database should get 500, got {repr (status, text)}"
        (status == .internalServerError && (text.splitOn "/problems/internal").length == 2)

/-- What a `POST` to `target` with the `headers` is answered with. -/
def postWith (target : String) (headers : List (String × String)) : IO (Status × String) := do
  let uri ← parseTarget target
  let body ← Async.block Body.empty
  let builder :=
    headers.foldl (init := Request.post uri) fun builder (name, value) =>
      (builder.header? name value).getD builder
  answer (builder.body body)

#eval
  show IO Unit from do
    for (headers, status, text) in
      [([("idempotency-key", "k1")], Status.ok, "POST /keyed k1"),
        ([("Idempotency-Key", "\"k1\"")], .ok, "POST /keyed \"k1\""),
        ([("idempotency-key", "a, b")], .ok, "POST /keyed a, b")] do
      let result ← postWith "/keyed" headers
      check s!"{repr headers} should get {repr (status, text)}, got {repr result}"
          (result == (status, text))
    for headers in [[], [("idempotency-key", "a"), ("idempotency-key", "b")]] do
      let (status, text) ← postWith "/keyed" headers
      check s!"{repr headers} should get 400 for the header, got {repr (status, text)}"
          (status == .badRequest && text.startsWith "{\"type\":\"/problems/header\"")

#eval
  show IO Unit from do
    for (headers, status, text) in
      [([("if-match", "\"3\"")], Status.ok, "{3}"), ([("If-Match", "*")], .ok, "*"),
        ([("if-match", "\"1\", W/\"2\""), ("if-match", "\"4\"")], .ok, "{1,4}")] do
      let result ← postWith "/guarded" headers
      check s!"{repr headers} should get {repr (status, text)}, got {repr result}"
          (result == (status, text))
    let (status, _) ← postWith "/guarded" []
    check s!"a request without If-Match should get 428, got {repr status}"
        (status == .preconditionRequired)
    let (status, _) ← postWith "/guarded" [("if-match", "nonsense")]
    check s!"a malformed If-Match should get 400, got {repr status}" (status == .badRequest)

/-- What a `GET` for `target` with the `headers` is answered with. -/
def getWith (target : String) (headers : List (String × String)) : IO (Status × String) := do
  let uri ← parseTarget target
  let body ← Async.block Body.empty
  let builder :=
    headers.foldl (init := Request.get uri) fun builder (name, value) =>
      (builder.header? name value).getD builder
  answer (builder.body body)

#eval
  show IO Unit from do
    for (headers, status, text) in
      [([], Status.ok, "seven"), ([("if-none-match", "\"7\"")], .notModified, ""),
        ([("If-None-Match", "W/\"7\"")], .notModified, ""),
        ([("if-none-match", "\"6\""), ("if-none-match", "\"7\"")], .notModified, ""),
        ([("if-none-match", "*")], .notModified, ""),
        ([("if-none-match", "\"6\"")], .ok, "seven")] do
      let result ← getWith "/tagged" headers
      check s!"{repr headers} should get {repr (status, text)}, got {repr result}"
          (result == (status, text))
    let (status, _) ← getWith "/tagged" [("if-none-match", "nonsense")]
    check s!"a malformed If-None-Match should get 400, got {repr status}" (status == .badRequest)
    let (status, text) ← getWith "/plaintext" [("if-none-match", "nonsense")]
    check s!"a reply without a tag should ignore the header, got {repr (status, text)}"
        (status == .ok)

#eval
  show IO Unit from do
    let result ← postWith "/fresh" [("if-none-match", "*")]
    check s!"If-None-Match: * should reach the handler, got {repr result}"
        (result == (.ok, "fresh"))
    let (status, _) ← postWith "/fresh" []
    check s!"a write without If-None-Match should get 428, got {repr status}"
        (status == .preconditionRequired)
    let (status, _) ← postWith "/fresh" [("if-none-match", "\"7\"")]
    check s!"a list of tags on a write should get 400, got {repr status}" (status == .badRequest)
