module

/-!
Breaks Espal on purpose, one change at a time, and checks that a proof or a test notices.
`lake exe mutate` in `tests/` applies each mutation in `mutations` to the sources, runs the build
and the tests, and puts the file back. A mutation that nothing notices is a claim that no longer
has a check behind it, and it fails the run.

`lake exe mutate cursor` runs the mutations whose name holds `cursor`. Run it on a clean checkout,
since it edits files under `packages/`. A run that is stopped halfway can leave one file changed,
and `git checkout packages` puts it back.
-/

/-- What has to notice a mutation. -/
inductive Notices where
  /-- A proof, so the root package no longer builds. -/
  | proof
  /-- A test module in `tests/`, which no longer builds. -/
  | tests (module : String)
  /-- `lake exe auth-test`, which runs the compiled C. -/
  | authTest
  /-- `lake exe postgres-test`, which needs a server named by `ESPAL_TEST_DATABASE`. Without the
  variable the mutation is skipped. -/
  | postgresTest

/-- One change to the sources that makes Espal wrong. -/
structure Mutation where
  /-- What the change does, as a reader would say it. -/
  name : String
  /-- The file, from the repository's root. -/
  file : String
  /-- Text that the file holds once. -/
  find : String
  /-- The text that takes its place. -/
  replace : String
  /-- What has to notice. A proof listed here must fail the build on its own, before any test
  runs. -/
  notices : Notices

def jwt : String :=
  "packages/espal-auth/EspalAuth/Jwt.lean"

def mac : String :=
  "packages/espal-auth/EspalAuth/Mac.lean"

def macC : String :=
  "packages/espal-auth/c/mac.c"

def apiTable : String :=
  "packages/espal-route/EspalRoute/Api.lean"

def cursor : String :=
  "packages/espal-auth/EspalAuth/Cursor.lean"

def link : String :=
  "packages/espal-route/EspalRoute/Link.lean"

def page : String :=
  "packages/espal-route/EspalRoute/Page.lean"

def query : String :=
  "packages/espal-core/EspalCore/Query.lean"

def paging : String :=
  "packages/espal-core/EspalCore/Paging.lean"

def prepared : String :=
  "packages/espal-query/EspalQuery/Prepared.lean"

def wire : String :=
  "packages/espal-query/EspalQuery/Wire.lean"

def guarded : String :=
  "packages/espal-core/EspalCore/Guarded.lean"

def reply : String :=
  "packages/espal-core/EspalCore/Reply.lean"

def pqC : String :=
  "packages/espal-postgres/c/pq.c"

def connection : String :=
  "packages/espal-postgres/EspalPostgres/Connection.lean"

def pool : String :=
  "packages/espal-postgres/EspalPostgres/Pool.lean"

def serve : String :=
  "packages/espal-http/EspalHttp/Serve.lean"

def mutations : List Mutation :=
  [ -- Tokens.
    ⟨"token: the MAC is not checked", jwt,
      "      if rules.keys.any fun key => sameBytes (key.mac (signingInput payload).toUTF8) macBytes then",
      "      if (rules.keys.any fun key => sameBytes (key.mac (signingInput payload).toUTF8) macBytes) || true then",
      .proof⟩,
    ⟨"token: the issuer is not checked", jwt, "if read.issuer ≠ rules.issuer then .error .issuer",
      "if false then .error .issuer", .proof⟩,
    ⟨"token: the audience is not checked", jwt,
      "if rules.audience ∉ read.audiences then .error .audience", "if false then .error .audience",
      .proof⟩,
    ⟨"token: the audience matches by its start", jwt,
      "if rules.audience ∉ read.audiences then .error .audience",
      "if ¬read.audiences.any (·.startsWith rules.audience) then .error .audience", .proof⟩,
    ⟨"token: accepted at its expiry", jwt,
      "else if seconds < read.claims.expires.toNat then .ok read.claims",
      "else if seconds < read.claims.expires.toNat + 1 then .ok read.claims", .proof⟩,
    ⟨"token: an audience list skips what isn't text", jwt,
      "    many.toList.mapM fun\n      | .str one => some one\n      | _ => none",
      "    some\n      (many.toList.filterMap fun\n        | .str one => some one\n        | _ => none)",
      .tests "EspalTests.Jwt"⟩,
    ⟨"token: the clock is read in milliseconds", jwt, "verify rules (clock / 1000) token",
      "verify rules clock token", .proof⟩,
    -- Members-only routes.
    ⟨"member: a request from nobody is admitted", guarded,
      "    | Option.none =>\n      pure (.error Reply.unauthorized)",
      "    | Option.none =>\n      pure (.ok Option.none)", .proof⟩,
    ⟨"member: the member loses its subject", guarded, "Member.mk identity.tenant identity.subject",
      "Member.mk identity.tenant \"\"", .proof⟩,
    ⟨"member: the handler runs against no tenant's database", serve,
      "(database (identity.map (·.tenant)))", "(database none)", .tests "EspalTests.Member"⟩,
    ⟨"member: the bearer scheme must be capitalized", reply,
      "if (String.ofList (chars.take 7)).toLower == \"bearer \" then",
      "if String.ofList (chars.take 7) == \"Bearer \" then", .tests "EspalTests.Member"⟩,
    ⟨"member: the first of two authorization headers is read", reply,
      "  match head.authorization with\n  | [value] =>",
      "  match head.authorization with\n  | value :: _ =>", .tests "EspalTests.Member"⟩,
    -- Keys for each kind.
    ⟨"kinds: two kinds share a label", mac, "| .cursor => \"espal/cursor\"",
      "| .cursor => \"espal/session\"", .proof⟩,
    ⟨"kinds: every kind gets the same key", mac, "kbkdfSha384 root.secret.reveal kind.label.toUTF8",
      "kbkdfSha384 root.secret.reveal \"espal\".toUTF8", .authTest⟩,
    ⟨"kinds: a kind's key is the root", mac,
      ".wrap (kbkdfSha384 root.secret.reveal kind.label.toUTF8)", "root.secret", .authTest⟩,
    ⟨"kinds: the roots' keys come in reverse", mac, "roots.filterMap (·.key? kind)",
      "roots.reverse.filterMap (·.key? kind)", .authTest⟩,
    ⟨"kinds: the KDF leaves the label out", macC,
      "OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, lean_sarray_cptr(label),\n                                        lean_sarray_size(label)),",
      "OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, lean_sarray_cptr(label), 0),",
      .authTest⟩,
    ⟨"kinds: the KDF uses SHA-256", macC, "\"SHA2-384\"", "\"SHA2-256\"", .authTest⟩,
    ⟨"mac: the comparison looks at the length alone", macC,
      "return CRYPTO_memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), size) == 0;", "return 1;",
      .authTest⟩,
    -- Cursors.
    ⟨"cursor: the MAC leaves the scope out", cursor,
      "⟨(scope.bytes ++ (expiryBytes expires ++ position.data.toList)).toArray⟩",
      "⟨(expiryBytes expires ++ position.data.toList).toArray⟩", .proof⟩,
    ⟨"cursor: the MAC leaves the tenant out", cursor,
      "tenantBytes scope.tenant ++ (segmentBytes scope.collection ++ filterBytes scope.filters)",
      "segmentBytes scope.collection ++ filterBytes scope.filters", .proof⟩,
    ⟨"cursor: the MAC leaves the expiry out", cursor,
      "⟨(scope.bytes ++ (expiryBytes expires ++ position.data.toList)).toArray⟩",
      "⟨(scope.bytes ++ position.data.toList).toArray⟩", .proof⟩,
    ⟨"cursor: texts are joined with no end mark", cursor, "  frame value.toUTF8.data.toList",
      "  value.toUTF8.data.toList", .proof⟩,
    ⟨"cursor: an end mark inside a text is not escaped", cursor,
      "    if byte = 0 then 1 :: 1 :: frame rest", "    if byte = 77 then 1 :: 1 :: frame rest",
      .proof⟩,
    ⟨"cursor: the filters after the first are left out", cursor,
      "  | (name, value) :: rest => 1 :: (text name ++ (text value ++ filterBytes rest))",
      "  | (name, value) :: _ => 1 :: (text name ++ (text value ++ filterBytes []))", .proof⟩,
    ⟨"cursor: accepted at its expiry", cursor,
      "if seconds < expires.toNat then .ok position else .error .expired",
      "if seconds < expires.toNat + 1 then .ok position else .error .expired", .proof⟩,
    ⟨"cursor: the MAC is not checked", cursor,
      "        if keys.any fun key => sameBytes (key.mac (message scope expires position)) macBytes then",
      "        if (keys.any fun key => sameBytes (key.mac (message scope expires position)) macBytes) || true then",
      .proof⟩,
    -- Pages.
    ⟨"page: a link's query keeps `>`", link, "    b == 0x7e", "    b == 0x7e || b == 0x3e", .proof⟩,
    ⟨"page: a size above 100 is kept", query, "⟨min (max n 1) 100, by omega, by omega⟩",
      "⟨max n 1, by omega, by omega⟩", .proof⟩,
    ⟨"page: the header leaves out `<`", page, "  \"<\" ++ toString next ++ \">; rel=\\\"next\\\"\"",
      "  toString next ++ \">; rel=\\\"next\\\"\"", .proof⟩,
    ⟨"page: the default size is 100", query, "⟨25, by decide, by decide⟩",
      "⟨100, by decide, by decide⟩", .tests "EspalTests.ApiPage"⟩,
    ⟨"page: a malformed size reads as 1", query,
      "(((text.bind natOfDigits?).map PageSize.ofNat).getD .default)",
      "(PageSize.ofNat ((text.bind natOfDigits?).getD 0))", .proof⟩,
    -- Paging with cursors.
    ⟨"paging: the scope leaves out the tenant", paging, "  ⟨tenant, path, query.filter fun pair",
      "  ⟨none, path, query.filter fun pair", .tests "EspalTests.ApiPaged"⟩,
    ⟨"paging: the scope leaves out the path", paging, "  ⟨tenant, path, query.filter fun pair",
      "  ⟨tenant, [], query.filter fun pair", .tests "EspalTests.ApiPaged"⟩,
    ⟨"paging: the scope leaves out the filters", paging,
      "query.filter fun pair => pair.1 != \"cursor\" && pair.1 != \"limit\"⟩",
      "(query.filter fun pair => pair.1 != \"cursor\" && pair.1 != \"limit\").take 0⟩", .proof⟩,
    ⟨"paging: the scope keeps the cursor", paging,
      "query.filter fun pair => pair.1 != \"cursor\" && pair.1 != \"limit\"⟩",
      "query.filter fun pair => pair.1 != \"limit\"⟩", .proof⟩,
    ⟨"paging: a second cursor is ignored", paging, "  | _ :: _ :: _ => .error .malformed",
      "  | text :: _ :: _ => (pager.verify scope seconds text).bind fun bytes =>\n    match Position.read? bytes with\n    | some position => .ok ⟨some position⟩\n    | none => .error .malformed",
      .proof⟩,
    ⟨"paging: the next link keeps the old cursor", paging,
      "    query.filter (·.1 != \"cursor\") ++", "    query ++", .proof⟩,
    ⟨"paging: a cursor stays good a second longer", page,
      "let expires := UInt64.ofNat (seconds + pager.lifetime)",
      "let expires := UInt64.ofNat (seconds + pager.lifetime + 1)", .tests "EspalTests.ApiPaged"⟩,
    ⟨"paging: a refused cursor starts the list again", page, "      pure Reply.badCursor",
      "      pure Reply.internalError", .tests "EspalTests.ApiPaged"⟩,
    ⟨"paging: a pair's first part has no length", paging,
      "  List.replicate first.length 1 ++ 0 :: (first ++ second)", "  0 :: (first ++ second)",
      .proof⟩,
    ⟨"paging: a path segment has no end mark", cursor,
      "  | segment :: rest => 1 :: (text segment ++ segmentBytes rest)",
      "  | segment :: rest => 1 :: (segment.toUTF8.data.toList ++ segmentBytes rest)", .proof⟩,
    ⟨"paging: the pager signs for no tenant", cursor,
      "    | key :: _ => Cursor.sign key scope expires position",
      "    | key :: _ => Cursor.sign key { scope with tenant := none } expires position", .proof⟩,
    -- Prepared queries.
    ⟨"prepared: a placeholder has no cast", prepared,
      "(entry.1, \"$\" ++ Text.nat (index + 1) ++ \"::\" ++ type)",
      "(entry.1, \"$\" ++ Text.nat (index + 1))", .tests "EspalTests.QueryPrepared"⟩,
    ⟨"prepared: placeholders count from zero", prepared,
      "(entry.1, \"$\" ++ Text.nat (index + 1) ++ \"::\" ++ type)",
      "(entry.1, \"$\" ++ Text.nat index ++ \"::\" ++ type)", .tests "EspalTests.QueryPrepared"⟩,
    ⟨"prepared: a nullable parameter is prepared", prepared,
      "        if type.nullable then .error (.nullable name) else .ok (.named name, pgType type.ty)",
      "        .ok (.named name, pgType type.ty)", .tests "EspalTests.QueryPrepared"⟩,
    ⟨"prepared: a parameter's name can start a cast", prepared,
      "    if !plainName name then .error (.name name)", "    if false then .error (.name name)",
      .tests "EspalTests.QueryPrepared"⟩,
    ⟨"prepared: two parameters share a placeholder", prepared,
      "  if let some placeholder := repeated? (compiled.params.toList.map (·.1)) then",
      "  if let some placeholder := repeated? [] then", .tests "EspalTests.QueryPrepared"⟩,
    ⟨"prepared: any parameter of the name binds a slot", prepared,
      "  match params.find? (·.1 == name) with\n  | some (_, type) => !type.nullable",
      "  match params.find? (fun p => p.1 == name && !p.2.nullable) with\n  | some (_, type) => !type.nullable",
      .proof⟩,
    ⟨"prepared: a slot takes the first parameter's value", prepared,
      "  (env.toCells.find? (·.1 == name)).bind", "  env.toCells.head?.bind", .proof⟩,
    ⟨"prepared: a row with too many cells is read", prepared,
      "  | [], _ :: _ => .error \"a row has more cells than the query's schema\"",
      "  | [], _ :: _ => .ok .nil", .tests "EspalTests.QueryPrepared"⟩,
    ⟨"prepared: an int8 is cast to int4", prepared, "  | .long => \"int8\"",
      "  | .long => \"int4\"", .tests "EspalTests.QueryPrepared"⟩,
    ⟨"prepared: the text holds a parameter's value", prepared, "  { sql := p.sql, params :=",
      "  { sql := p.sql ++ ((p.slots.map (Slot.text env)).headD \"\"), params :=", .proof⟩,
    ⟨"prepared: a name inside a string is replaced", wire,
      "    scan entries rest (if b == quote then .plain else .quoted quote) (b :: done)",
      "    scan entries rest .plain (b :: done)", .tests "EspalTests.QueryWire"⟩,
    ⟨"prepared: the shorter placeholder wins", wire,
      "(best.map (·.1.length)).getD 0 < entry.1.length then some entry",
      "(best.map (·.1.length)).getD 0 ≥ entry.1.length || best.isNone then some entry",
      .tests "EspalTests.QueryWire"⟩,
    ⟨"prepared: a cast's second colon starts a name", wire, "if rest.head? == some 58 then scan",
      "if rest.head? == some 0 then scan", .tests "EspalTests.QueryWire"⟩,
    -- The Postgres binding, connection and pool.
    ⟨"postgres: a NUL byte is sent on", connection,
      "  if s.sql.contains '\\x00' || s.params.any (·.contains '\\x00') then", "  if false then",
      .postgresTest⟩,
    ⟨"postgres: the binding sends a NUL byte on", pqC,
      "  return strlen(lean_string_cstr(s)) != lean_string_size(s) - 1;", "  return 0;",
      .postgresTest⟩,
    ⟨"postgres: too many parameters reach the binding", connection,
      "if maxParams < s.params.size then", "if false then", .postgresTest⟩,
    ⟨"postgres: a batch skips the check before sending", connection,
      "  if let some refusal := ss.findSome? unsendable? then",
      "  if let some refusal := (none : Option Refusal) then", .postgresTest⟩,
    ⟨"postgres: an empty statement ends the connection", pqC,
      "st == PGRES_TUPLES_OK || st == PGRES_COMMAND_OK || st == PGRES_EMPTY_QUERY",
      "st == PGRES_TUPLES_OK || st == PGRES_COMMAND_OK", .postgresTest⟩,
    ⟨"postgres: a result the client can't read has no message", pqC,
      ": \"the server sent a result this client doesn't read\");", ": \"\");", .postgresTest⟩,
    ⟨"postgres: a closed pool connects again", pool, "        if ← pool.closed.get then",
      "        if ← (pure false : BaseIO Bool) then", .postgresTest⟩,
    -- Paths and request targets.
    ⟨"path: a trailing slash reaches the route", apiTable,
      "  if slashed path then none else matchTable t.routes method path",
      "  if false then none else matchTable t.routes method path", .proof⟩,
    ⟨"path: the root counts as slashed", apiTable,
      "  1 < path.length && path.getLast? == some \"\"", "  path.getLast? == some \"\"",
      .tests "EspalTests.ApiMethod"⟩,
    ⟨"path: the server lets a trailing slash through", serve,
      "      if slashed (decodedPath request.line.uri) then t.unmatched request",
      "      if false then t.unmatched request", .tests "EspalTests.Serve"⟩,
    ⟨"path: a target that doesn't decode is served", serve,
      "    if !decodes request.line.uri then Reply.badTarget.toResponse",
      "    if false then Reply.badTarget.toResponse", .tests "EspalTests.Serve"⟩,
    ⟨"path: only the path is checked for decoding", serve,
      "  target.path.segments.all (·.decode.isSome) &&\n    target.query.toArray.all fun (key, value) =>\n      key.decode.isSome && (value.map (·.decode.isSome)).getD true",
      "  target.path.segments.all (·.decode.isSome)", .tests "EspalTests.Serve"⟩,
    ⟨"path: a query key is not checked for decoding", serve,
      "      key.decode.isSome && (value.map (·.decode.isSome)).getD true",
      "      (value.map (·.decode.isSome)).getD true", .tests "EspalTests.Serve"⟩,
    -- HEAD and OPTIONS.
    ⟨"methods: a HEAD reply keeps the body", apiTable,
      "    if method == .head then reply.withoutBody else reply", "    reply", .proof⟩,
    ⟨"methods: HEAD doesn't fall back to GET", apiTable,
      "  | none => if method == .head then t.match? .get path else none", "  | none => none",
      .proof⟩,
    ⟨"methods: every method falls back to GET", apiTable,
      "  | none => if method == .head then t.match? .get path else none",
      "  | none => t.match? .get path", .proof⟩,
    ⟨"methods: the GET row answers before a HEAD row", apiTable,
      "  match t.match? method path with\n  | some found => some found\n  | none => if method == .head then t.match? .get path else none",
      "  match (if method == .head then t.match? .get path else none) with\n  | some found => some found\n  | none => t.match? method path",
      .proof⟩,
    ⟨"methods: a HEAD row may write", apiTable,
      "      if r.methodText == \"GET\" || r.methodText == \"HEAD\" then\n        withRef r.ref <| liftTermElabM <| liftM <| Espal.Budget.ensureReads r.handler",
      "      if r.methodText == \"GET\" then\n        withRef r.ref <| liftTermElabM <| liftM <| Espal.Budget.ensureReads r.handler",
      .tests "EspalTests.ApiMethod"⟩,
    ⟨"methods: the server's HEAD doesn't fall back to GET", serve,
      "if isHead then (respond? routes request).orElse fun _ => respond? routes asGet",
      "if isHead then respond? routes request", .tests "EspalTests.Serve"⟩,
    ⟨"methods: OPTIONS gets 405", serve,
      "    if request.line.method == .options then (Reply.options (t.allowText path)).toResponse\n    else (Reply.methodNotAllowed (t.allowText path)).toResponse",
      "    (Reply.methodNotAllowed (t.allowText path)).toResponse", .tests "EspalTests.Serve"⟩,
    ⟨"methods: OPTIONS answers a path with no route", serve,
      "  if (t.allowed path).isEmpty then defaultNotFound request",
      "  if (t.allowed path).isEmpty && request.line.method != .options then defaultNotFound request",
      .tests "EspalTests.Serve"⟩]

/-- How often `part` occurs in `whole`. -/
def occurrences (whole part : String) : Nat :=
  (whole.splitOn part).length - 1

/-- Whether `command` with `args` succeeds when run in `cwd`. Its output is dropped. -/
def succeeds (cwd : String) (command : String) (args : Array String) : IO Bool := do
  let out ← IO.Process.output { cmd := command, args, cwd }
  return out.exitCode == 0

/-- The first error of the root package's build, or `none` when it builds. -/
def buildError : IO (Option String) := do
  let out ← IO.Process.output { cmd := "lake", args := #["build", "Espal"], cwd := ".." }
  if out.exitCode == 0 then
    return none
  let lines := (out.stdout ++ out.stderr).splitOn "\n"
  return some ((lines.find? fun line => occurrences line "error: " > 0).getD "the build failed")

/-- What noticed a mutation, or `none` when nothing did. -/
def noticedBy (notices : Notices) : IO (Option String) := do
  if let some error← buildError then
    return some s!"the build ({error})"
  match notices with
  | .proof =>
    return none
  | .tests module =>
    if ← succeeds "." "lake" #["build", module] then
      return none
    else
      return some module
  | .authTest =>
    unless ← succeeds "." "lake" #["build", "auth-test"] do
      return some "the build of auth-test"
    if ← succeeds "." "lake" #["exe", "auth-test"] then
      return none
    else
      return some "auth-test"
  | .postgresTest =>
    if (← IO.getEnv "ESPAL_TEST_DATABASE").isNone then
      return some "nothing, since ESPAL_TEST_DATABASE names no server (skipped)"
    unless ← succeeds "." "lake" #["build", "postgres-test"] do
      return some "the build of postgres-test"
    if ← succeeds "." "lake" #["exe", "postgres-test"] then
      return none
    else
      return some "postgres-test"

/-- Applies one mutation, looks for what notices, and puts the file back. The result says why
the mutation failed the run, if it did. -/
def try_ (mutation : Mutation) : IO (Option String) := do
  let path := "../" ++ mutation.file
  let original ← IO.FS.readFile path
  let count := occurrences original mutation.find
  if count != 1 then
    return some s!"its text occurs {count} times in {mutation.file}, and must occur once"
  IO.FS.writeFile path (original.replace mutation.find mutation.replace)
  let noticed ←
    try
      noticedBy mutation.notices
    finally
      IO.FS.writeFile path original
  match noticed with
  | some what =>
    IO.println s!"noticed by {what}: {mutation.name}"
    return none
  | none =>
    return some
        (match mutation.notices with
        | .proof => "the root package still builds, so no proof noticed"
        | .tests module => s!"{module} still builds"
        | .authTest => "auth-test still passes"
        | .postgresTest => "postgres-test still passes")

public def main (args : List String) : IO UInt32 := do
  let chosen :=
    mutations.filter fun mutation => args.all fun part => occurrences mutation.name part > 0
  if chosen.isEmpty then
    IO.eprintln "no mutation has that name"
    return 1
  let mut failed := 0
  for mutation in chosen do
    if let some why← try_ mutation then
      IO.eprintln s!"NOT NOTICED: {mutation.name}: {why}"
      failed := failed + 1
  if failed > 0 then
    IO.eprintln s!"mutate: {failed} of {chosen.length} mutations went unnoticed"
    return 1
  IO.println s!"mutate: all {chosen.length} mutations were noticed"
  return 0
