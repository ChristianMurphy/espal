module

import EspalHttp
meta import EspalHttp

/-!
Tests for members-only routes. A handler that takes a `Member` answers `401` to a request that
names nobody, and gets the tenant and subject of the identity otherwise. An open route never
authenticates. Through `Api.toHandler`, the handler's statements go to the database of the
identity's tenant, and `authenticate` runs against the database of no tenant.
-/

open Espal Routing Std Async Http

namespace MemberTests

def hello (_ : Public) : Text :=
  "hello"

def whoami (member : Member) : Text :=
  s!"{member.subject} of {member.tenant.id}"

/-- A handler whose capture is itself named `member`. -/
def note (who : Member) (member : Nat) (page : Option Nat) : Text :=
  s!"{who.subject} reads note {member} page {page.getD 1}"

def count (_ : Member) : Eff Text := do
  let rows ← query ⟨"select count(*) from notes", #[]⟩
  return s!"{rows.size} rows"

def openCount (_ : Public) : Eff Text := do
  let rows ← query ⟨"select count(*) from pages", #[]⟩
  return s!"{rows.size} pages"

api Site where
  GET "/hello" => hello
  GET "/me" => whoami
  GET "/notes/:member" => note
  GET "/count" => count
  GET "/pages" => openCount

def ada : Identity :=
  ⟨⟨"acme", by decide⟩, "ada"⟩

def bob : Identity :=
  ⟨⟨"globex", by decide⟩, "bob"⟩

/-- The status, the text and the `WWW-Authenticate` header of a reply. -/
def shown (reply : Option Reply) : Option (UInt16 × String × Option String) :=
  reply.map fun reply =>
    (reply.status, (String.fromUTF8? reply.body).getD "",
      (reply.headers.find? (·.1 == "www-authenticate")).map (·.2))

/-! A members-only route answers its member, and each member gets their own tenant and subject. -/

#guard shown (Site.reply? .get ["me"] (identity := some ada)) == some (200, "ada of acme", none)

#guard shown (Site.reply? .get ["me"] (identity := some bob)) == some (200, "bob of globex", none)

#guard
  shown (Site.reply? .get ["notes", "7"] (query := [("page", "3")]) (identity := some ada)) ==
    some (200, "ada reads note 7 page 3", none)

/-! Nobody gets `401` with the `Bearer` challenge, and no reason. -/

#guard
  shown (Site.reply? .get ["me"]) ==
    some
      (401,
        "{\"type\":\"/problems/unauthorized\",\"title\":\"The request names no member\",\"status\":401}",
        some "Bearer")

#guard (Site.reply? .get ["notes", "7"]).map (·.status) == some 401

/-! An open route answers anyone, with or without an identity. -/

#guard shown (Site.reply? .get ["hello"]) == some (200, "hello", none)

#guard shown (Site.reply? .get ["hello"] (identity := some ada)) == some (200, "hello", none)

/-! The table holds each row behind the guard its access value asks for. -/

/--
info: MemberTests.Site.pathTo_whoami :
  matchTable Site.routes Method.get (pathTo whoami) =
    some
      ({ method := Method.get, segs := [PathSeg.lit "me" ⋯] },
        Guarded.member fun member => Endpoint.ofRead (whoami member))
-/
#guard_msgs in
#check Site.pathTo_whoami

/--
info: MemberTests.Site.pathTo_hello :
  matchTable Site.routes Method.get (pathTo hello) =
    some ({ method := Method.get, segs := [PathSeg.lit "hello" ⋯] }, Guarded.open (Endpoint.ofRead (hello { })))
-/
#guard_msgs in
#check Site.pathTo_hello

/--
info: MemberTests.Site.linkTo_note (member : Nat) (page : Option Nat) (identity : Espal.Identity) (head : Head)
  (bytes : ByteArray) :
  Option.map (fun m => m.snd.reply (some identity) (linkTo note member page).query head bytes)
      (matchTable Site.routes Method.get (linkTo note member page).path) =
    some
      ((Guarded.member fun member' => Endpoint.ofRead (note member' member page)).reply (some identity) [] head bytes)
-/
#guard_msgs in
#check Site.linkTo_note

/-! `admit` runs `authenticate` only for a members-only route. This one logs each call. -/

def knows (name : String) : Authenticate := fun head => do
  log "authenticated"
  return if head.bearer? == some name then some ada else none

/-- What `admit` decides for the route at `path`, and the lines logged. -/
def admitted (path : List String) (head : Head) : Option (Option (Option String) × List String) :=
  (matchTable Site.routes .get path).map fun found =>
    let (result, after) := (found.2.admit (knows "t") head).eval { clock := 0 }
    (result.toOption.map (·.map (·.subject)), after.logs)

#guard admitted ["hello"] {} == some (some none, [])

#guard admitted ["me"] {} == some (none, ["authenticated"])

#guard
  admitted ["me"] { authorization := ["Bearer t"] } == some (some (some "ada"), ["authenticated"])

#guard admitted ["me"] { authorization := ["Bearer u"] } == some (none, ["authenticated"])

/-! `Head.bearer?` reads one `Authorization` header with the `Bearer` scheme in any letter case. -/

def bearer (values : List String) : Option String :=
  ({ authorization := values } : Head).bearer?

#guard bearer ["Bearer abc.def"] == some "abc.def"

#guard bearer ["bearer abc"] == some "abc"

#guard bearer ["BEARER abc"] == some "abc"

-- The token is the rest of the value, unchanged, so a second space stays in it.
#guard bearer ["Bearer  abc"] == some " abc"

#guard bearer ["Bearer "] == some ""

#guard bearer [] == none

#guard bearer ["Bearer a", "Bearer a"] == none

#guard bearer ["Basic abc"] == none

#guard bearer ["Bearer"] == none

#guard bearer ["Bearerabc"] == none

#guard bearer [" Bearer abc"] == none

#guard bearer ["Bearer\tabc"] == none

/-! Through the server, a member's statements go to their tenant's database. -/

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do
    throw (IO.userError label)

/-- The status and text that `Site` answers a `GET` for `target` with, and each statement the
database saw with the tenant it was sent for. `authenticate` reads the token as a name, and looks
it up with a statement of its own. -/
def served (target : String) (headers : List (String × String)) :
    IO (Status × String × Option String × List (Option String × String)) := do
  let some uri := RequestTarget.parse? target
    | throw (IO.userError s!"test target {target.quote} is not a valid request target")
  let body ← Async.block Body.empty
  let seen ← IO.mkRef ([] : List (Option String × String))
  let database (tenant : Option Tenant) : Database :=
    let record (s : Statement) : Async Answer := do
      seen.modify (· ++ [(tenant.map (·.id), s.sql)])
      return .ok #[#[some "3"]]
    { query := record, statement := record, atomically := fun _ => return .ok [] }
  let authenticate : Authenticate := fun head => do
    match head.bearer? with
    | some "ada" =>
      let _ ← query ⟨"select 1 from members", #[]⟩
      return some ada
    | some "bob" =>
      return some bob
    | _ =>
      return none
  let builder :=
    headers.foldl (init := Request.get uri) fun builder (name, value) =>
      (builder.header? name value).getD builder
  let (status, text, challenge) ←
    Async.block <|
        ContextAsync.run do
          let response ←
            (Site.toHandler (database := database) (authenticate := authenticate)).onRequest
                (builder.body body)
          let text ←
            match ← response.body.recv with
            | some chunk =>
              pure ((String.fromUTF8? chunk.data).getD "")
            | none =>
              pure ""
          let challenge :=
            (Header.Name.ofString? "www-authenticate").bind response.line.headers.get?
          return (response.line.status, text, challenge.map (·.value))
  return (status, text, challenge, ← seen.get)

#eval
  show IO Unit from do
    let result ← served "/me" [("authorization", "Bearer bob")]
    check s!"bob should reach /me, got {repr result}" (result == (.ok, "bob of globex", none, []))
    let result ← served "/me" [("Authorization", "bearer bob")]
    check s!"the header's letter case should make no difference, got {repr result}"
        (result == (.ok, "bob of globex", none, []))
    -- The lookup runs for no tenant, and the handler's statement runs for the member's tenant.
    let result ← served "/count" [("authorization", "Bearer ada")]
    check s!"ada's statement should go to acme's database, got {repr result}"
        (result ==
          (.ok, "1 rows", none,
            [(none, "select 1 from members"), (some "acme", "select count(*) from notes")]))
    let result ← served "/count" [("authorization", "Bearer bob")]
    check s!"bob's statement should go to globex's database, got {repr result}"
        (result == (.ok, "1 rows", none, [(some "globex", "select count(*) from notes")]))
    for headers in
      [[], [("authorization", "Bearer eve")], [("authorization", "Basic ada")],
        [("authorization", "Bearer ada"), ("authorization", "Bearer ada")]] do
      let (status, text, challenge, seen) ← served "/count" headers
      check
          s!"{repr headers} should get 401 and send no handler statement, got {repr (status, text, seen)}"
          (status == .unauthorized && (text.splitOn "/problems/unauthorized").length == 2 &&
            challenge == some "Bearer" &&
            seen.all (·.1.isNone) &&
            !seen.any (·.2 == "select count(*) from notes"))
    -- An open route sends its statements for no tenant, and nothing authenticates.
    let result ← served "/pages" [("authorization", "Bearer ada")]
    check s!"an open route should run for no tenant, got {repr result}"
        (result == (.ok, "1 pages", none, [(none, "select count(*) from pages")]))

end MemberTests
