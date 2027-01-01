/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Access
public import EspalCore.Budget
public meta import EspalCore.Budget
public import EspalCore.ETag
public import EspalCore.Guarded
public import EspalCore.Handler
public import EspalCore.IfNoneMatch
public import EspalCore.Reply
public import EspalRoute.Page
public import EspalRoute.Table
public meta import EspalRoute.Table
public meta import Lean.Elab.Command
public import Routing.Trie

/-!
# The `api` command

```lean
api Bench where
  GET "/plaintext"  => plaintext
  GET "/users/:id"  => showUser
```

declares `Bench : Api Guarded`, a lean-routing table whose links reach their routes. Each row
gives a method, a path and a handler. The handler's signature gives the rest. Its first argument is
the access value. The path capture with the same name fills a later argument, which must be a `Nat`
or a `String`. An argument of type `IdempotencyKey` reads the `Idempotency-Key` header, under a
scope made of the row's method and path, and only a POST, PUT or PATCH row takes one. A request
without one usable key gets `400`. An argument of type `IfMatch` reads the `If-Match` header,
and only a POST, PUT, PATCH or DELETE row takes one. A request without the header gets `428`.
An argument of type `IfAbsent` reads `If-None-Match: *` in the same way, on a POST, PUT or PATCH
row, and a handler takes one of the two. Every GET row's reply is checked against the request's
`If-None-Match` header, and a tagged reply that matches becomes `304`.
An argument of type `After` holds the position from the request's `cursor`, on a GET row whose
handler returns a `Paged`. A refused cursor gets `400`, and such a row has no `linkTo` theorem.
An argument with no capture of its name reads the query parameter of that name
when its type has a `FromQuery` instance. At most one other argument is left, and it is the request
body. Its type needs a `FromBody` instance, and only a POST, PUT or PATCH row takes one. The result type
needs a `ToAnswer` instance, and the command wraps each handler into an `Endpoint`. A plain value
has one through `ToReply`, and so do `Handler α` and `Fails ε α`, whose programs may read the clock,
draw random numbers and log.

For each handler `h`, the command also declares `pathTo h` and a theorem `Bench.pathTo_h`.
`pathTo h` builds the decoded path of a link to `h` from `h`'s arguments. The theorem shows that
`matchTable` sends that path to `h`'s endpoint with those arguments. The command fails to compile when a route would
catch a link built for a later route with the same method.

The command also declares `linkTo h` and a theorem `Bench.linkTo_h`. `linkTo h` takes `h`'s
captures and query arguments and builds a `Link`, which holds the path and the query parameters.
The theorem shows that following the link gives the reply of `h` for those arguments. A handler
gets no `linkTo` when one of its query arguments has no `LawfulQuery` instance.

A handler can link to another row of its own table. It takes that row's `LinkTo` or `PathTo`
instance as an instance argument, and the command fills it when it builds the table.
`[links_to% h]` writes the `LinkTo` argument for the handler `h`.

A handler that returns a program must stay within a limit on database statements. A row states
its own with `limit n` after the handler, a table states one for its rows with
`api Name (limit := n) where`, and otherwise the option `espal.statementLimit` applies, which is 10
unless the app sets it. The command checks the handler's `budget` theorem, or infers the budget
when the handler has none.

A handler behind a `GET` or `HEAD` row must leave the database as it was. The command proves `ReadOnly` for
it, as the theorem `h.readOnly`, and refuses a handler that sends a statement with `statement`.
Such a handler reads with `query`.

`#routes Name` lists a table's rows with each handler's budget and the row's limit. Hovering a
row's path shows the handler's `budget` theorem.
-/

@[expose] public section

namespace Espal

universe u v
open Routing Espal.Route

/-- A route table whose links reach their routes. The `api` command builds one. -/
structure Api (α : Type u) where
  /-- The routes, tried in order. -/
  routes : List (Route α)
  /-- No route accepts a link built for a later route with the same method. -/
  links_disjoint : linksDisjoint routes = true

/-- Every link to a route in `api` reaches that route, with the arguments it was built from. -/
theorem Api.matchTable_pathOf {α : Type u} (t : Api α) (i : Fin t.routes.length)
    (args : Args t.routes[i].segs) (hl : Linkable t.routes[i].segs args) :
    matchTable t.routes t.routes[i].method (pathOf t.routes[i].segs args) =
      some
        (⟨t.routes[i].method, t.routes[i].segs⟩,
          applyHandler t.routes[i].segs t.routes[i].handler args) :=
  Espal.Route.matchTable_pathOf t.links_disjoint i args hl

/-- `t` with `f` applied to each handler's result. Mapping keeps each route's method and pattern, so
`t`'s proof carries over. -/
def Api.map {α : Type u} {β : Type v} (f : α → β) (t : Api α) : Api β where
  routes := t.routes.map (mapRoute f)
  links_disjoint := (linksDisjoint_map f t.routes).trans t.links_disjoint

/-- lean-routing's route index over `t`'s routes. `t`'s own proof shows that no route is shadowed,
so building it checks nothing again. -/
def Api.index {α : Type u} (t : Api α) : RouteIndex α :=
  RouteIndex.of t.routes (unshadowed_of_linksDisjoint t.links_disjoint)

/-- Whether `path` ends in a slash after a segment, as `/users/` does. The root `/` decodes to one
empty segment and is not slashed. -/
def slashed (path : List String) : Bool :=
  1 < path.length && path.getLast? == some ""

/-- The route of `t` that answers `method` on `path`, with its handler applied to the captures.

lean-routing's `matchTable` accepts one trailing empty segment, so `/users/` would reach the row
for `/users`. A check on the declared path, such as a proxy rule, doesn't see that second
spelling. `match?` refuses a `slashed` path, so each route has one. -/
def Api.match? {α : Type u} (t : Api α) (method : Std.Http.Method) (path : List String) :
    Option (MatchedRoute × α) :=
  if slashed path then none else matchTable t.routes method path

/-- No route answers a slashed path. -/
theorem Api.match?_slashed {α : Type u} (t : Api α) (method : Std.Http.Method) (path : List String)
    (h : slashed path = true) : t.match? method path = none := by simp [Api.match?, h]

/-- A link that isn't slashed reaches its route through `match?`, with the arguments it was built
from. -/
theorem Api.match?_pathOf {α : Type u} (t : Api α) (i : Fin t.routes.length)
    (args : Args t.routes[i].segs) (hl : Linkable t.routes[i].segs args)
    (hs : slashed (pathOf t.routes[i].segs args) = false) :
    t.match? t.routes[i].method (pathOf t.routes[i].segs args) =
      some
        (⟨t.routes[i].method, t.routes[i].segs⟩,
          applyHandler t.routes[i].segs t.routes[i].handler args) := by
  have link := t.matchTable_pathOf i args hl
  simp only [Api.match?, hs, Bool.false_eq_true, ite_false]
  exact link

/-- The route of `t` that a request for `method` on `path` runs. A `HEAD` request with no row of
its own runs the `GET` row for the path, and `Api.reply?` then drops the body. -/
def Api.route? {α : Type u} (t : Api α) (method : Std.Http.Method) (path : List String) :
    Option (MatchedRoute × α) :=
  match t.match? method path with
  | some found => some found
  | none => if method == .head then t.match? .get path else none

/-- A `HEAD` request with no row of its own runs the `GET` row. -/
theorem Api.route?_head {α : Type u} (t : Api α) (path : List String)
    (h : t.match? .head path = none) : t.route? .head path = t.match? .get path := by
  simp [Api.route?, h, method_beq_self]

/-- A request with any other method runs only a row declared for that method. -/
theorem Api.route?_of_ne_head {α : Type u} (t : Api α) (method : Std.Http.Method)
    (path : List String) (h : method ≠ .head) : t.route? method path = t.match? method path := by
  unfold Api.route?
  split
  · next found => simp [found]
  · next
      missing =>
      have : (method == Std.Http.Method.head) = false := by
        cases same : method == Std.Http.Method.head
        · rfl
        · exact absurd (method_eq_of_beq same) h
      simp [missing, this]

/-- The methods that `path` answers in `t`, with `HEAD` wherever `GET` answers. A request for
`path` with any other method gets `405` when this list has a method, and `404` when it has none. -/
def Api.allowed {α : Type u} (t : Api α) (path : List String) : List Std.Http.Method :=
  ((t.routes.map fun route => route.method).eraseDups ++ [Std.Http.Method.head]).eraseDups.filter
    fun m => (t.route? m path).isSome

/-- A slashed path answers no method, so a request for it gets `404`. -/
theorem Api.allowed_slashed {α : Type u} (t : Api α) (path : List String)
    (h : slashed path = true) : t.allowed path = [] := by
  simp [Api.allowed, Api.route?, t.match?_slashed _ path h]

/-- A method with a matching row is the method of some route. -/
theorem Api.mem_methods_of_match? {α : Type u} (t : Api α) (path : List String)
    (m : Std.Http.Method) (h : (t.match? m path).isSome) : m ∈ t.routes.map (·.method) := by
  have h : (matchTable t.routes m path).isSome := by
    unfold Api.match? at h
    split at h
    · simp at h
    · exact h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨r, hr, hm⟩ := List.exists_of_findSome?_eq_some hx
  have hbeq : (r.method == m) = true := by
    simp only [Route.tryMatch, Route.tryDispatch] at hm
    split at hm <;> simp_all
  have : ReflBEq Std.Http.Method := ⟨method_beq_self _⟩
  have : LawfulBEq Std.Http.Method := ⟨method_eq_of_beq⟩
  exact List.mem_map.2 ⟨r, hr, eq_of_beq hbeq⟩

/-- `allowed` lists exactly the methods that a request for the path can use. -/
theorem Api.mem_allowed_iff {α : Type u} (t : Api α) (path : List String) (m : Std.Http.Method) :
    m ∈ t.allowed path ↔ (t.route? m path).isSome := by
  have : ReflBEq Std.Http.Method := ⟨method_beq_self _⟩
  have : LawfulBEq Std.Http.Method := ⟨method_eq_of_beq⟩
  simp only [Api.allowed, List.mem_filter, and_iff_right_iff_imp]
  intro h
  refine List.mem_eraseDups.2 (List.mem_append.2 ?_)
  by_cases head : m = .head
  · exact .inr (List.mem_singleton.2 head)
  · rw [t.route?_of_ne_head m path head] at h
    exact .inl (List.mem_eraseDups.2 (t.mem_methods_of_match? path m h))

/-- The reply of `t` to a request from `identity`, or from nobody, run against `world` with no
server. `none` means no route matches the method and path. A `HEAD` reply has no body. -/
def Api.reply? (t : Api Guarded) (method : Std.Http.Method) (path : List String)
    (query : Query := []) (head : Head := {}) (body : ByteArray := ByteArray.empty)
    (world : World := { clock := 0 }) (identity : Option Identity := none)
    (pager : Option Pager := none) : Option Reply :=
  (t.route? method path).map fun found =>
    let reply := (found.2.replyWith identity pager query head body).value world
    if method == .head then reply.withoutBody else reply

/-- The reply to a `HEAD` request with no row of its own is the `GET` reply without its body. -/
theorem Api.reply?_head (t : Api Guarded) (path : List String) (query : Query) (head : Head)
    (body : ByteArray) (world : World) (identity : Option Identity) (pager : Option Pager)
    (h : t.match? .head path = none) :
    t.reply? .head path query head body world identity pager =
      (t.reply? .get path query head body world identity pager).map Reply.withoutBody := by
  have isHead : (Std.Http.Method.head == Std.Http.Method.head) = true := method_beq_self _
  have isGet : (Std.Http.Method.get == Std.Http.Method.head) = false := by
    cases same : Std.Http.Method.get == Std.Http.Method.head
    · rfl
    · exact absurd (method_eq_of_beq same) (by decide)
  rw [Api.reply?, Api.reply?, t.route?_head path h, t.route?_of_ne_head .get path (by decide)]
  cases t.match? .get path <;> simp [isHead, isGet]

/-- The decoded path of a link to `handler`, as a function of the handler's arguments after the
access value. The `api` command declares an instance for each handler in its table. -/
class PathTo {τ : Type u} (handler : τ) (Path : outParam Type) where
  /-- The path, as a function of the handler's arguments. -/
  pathTo : Path

/-- The decoded path of a link to `handler`, as a function of the handler's arguments after the
access value. -/
def pathTo {τ : Type u} (handler : τ) {Path : Type} [PathTo handler Path] : Path :=
  PathTo.pathTo handler

/-- A link to `handler`, as a function of the handler's arguments after the access value, without
its body. The `api` command declares an instance for each handler whose query arguments have
`LawfulQuery` instances. -/
class LinkTo {τ : Type u} (handler : τ) (Fn : outParam Type) where
  /-- The link, as a function of the handler's arguments. -/
  linkTo : Fn

/-- A link to `handler`, as a function of the handler's arguments after the access value, without
its body. Captures fill the path, and query arguments fill the query. -/
def linkTo {τ : Type u} (handler : τ) {Fn : Type} [LinkTo handler Fn] : Fn :=
  LinkTo.linkTo handler

end Espal

namespace Espal.ApiCommand

open Lean Elab Command Meta Routing Espal.Route

/-- One row of an `api` table, with a method, a path and a handler. -/
syntax apiRoute := ident ppSpace str " => " ident (&" limit " num)?

/-- Declares an `Espal.Api` from rows of `METHOD "/path/:capture" => handler`. See the module
docstring. -/
syntax (name := apiCmd)
  "api " ident (" (" &"limit" " := " num ")")? " where" many1Indent(ppLine apiRoute) : command

/-- The methods a row can name, with their `Std.Http.Method` constructors. -/
private meta def methods : List (String × Name) :=
  [("GET", ``Std.Http.Method.get), ("HEAD", ``Std.Http.Method.head),
    ("POST", ``Std.Http.Method.post), ("PUT", ``Std.Http.Method.put),
    ("PATCH", ``Std.Http.Method.patch), ("DELETE", ``Std.Http.Method.delete),
    ("OPTIONS", ``Std.Http.Method.options)]

/-- A path segment before the handler's signature gives each capture its kind. -/
private meta inductive RawSeg where
  | lit (seg : PathSeg)
  | capture (name : String)

/-- The segments of `path`, or the reason it isn't a path an `api` row accepts. -/
private meta def parsePath (path : String) : Except String (List RawSeg) := do
  unless path.startsWith "/" do
    throw s!"path `{path}` must start with `/`."
  if path == "/" then
    return []
  let mut segs : Array RawSeg := #[]
  let mut names : Array String := #[]
  for part in (path.drop 1).toString.splitOn "/" do
    if part.isEmpty then
      throw s!"path `{path}` has an empty segment."
    if part.startsWith ":" then
      let name := (part.drop 1).toString
      if name.isEmpty then
        throw s!"path `{path}` has a capture with no name."
      if names.contains name then
        throw s!"path `{path}` captures `{name}` twice."
      names := names.push name
      segs := segs.push (.capture name)
    else if h : dotSegment part = false then
      segs := segs.push (.lit (.lit part h))
    else
      throw s!"path `{path}` has the segment `{part}`, which a client removes before sending."
  return segs.toList

/-- What the `api` command needs from one row, once its handler's signature is read. -/
private meta structure Row where
  ref : Syntax
  /-- The row's own statement limit, if it states one. -/
  limit? : Option Nat
  methodText : String
  method : Name
  path : String
  handler : Name
  /-- The segments, with each capture's kind taken from the handler. -/
  segs : List PathSeg
  /-- The handler's arguments that captures fill, in the handler's order, with their kinds. -/
  args : List (Name × CaptureKind)
  /-- All the handler's arguments after the access value, in order. -/
  callArgs : List Name
  /-- The arguments that query parameters fill, in order. -/
  queries : List Name
  /-- The types of the query arguments, in order, if each has a `LawfulQuery` instance. -/
  queryTypes? : Option (List Term)
  /-- The argument that the request body fills, if the handler has one. -/
  body? : Option Name
  /-- The argument that the `Idempotency-Key` header fills, if the handler has one. -/
  key? : Option Name
  /-- The argument that the `If-Match` header fills, if the handler has one. -/
  ifMatch? : Option Name
  /-- The `IfAbsent` argument that the `If-None-Match` header fills, if the handler has one. -/
  ifAbsent? : Option Name
  /-- The `After` argument that the request's cursor fills, if the handler has one. -/
  after? : Option Name
  /-- Whether the handler takes a `Member`, so the row needs one. -/
  member : Bool

/-- The last component of `n`, which names the declarations generated for it. -/
private meta def lastComponent (n : Name) : String :=
  match n.eraseMacroScopes with
  | .str _ s => s
  | other => other.toString

/-- The scope of the row's idempotency keys, which is its method and path, such as
`POST /orders`. A key used on one row is still new on another. -/
private meta def Row.scope (r : Row) : String :=
  s!"{r.methodText} {r.path}"

/-- How a row appears in an error message. -/
private meta def Row.display (r : Row) : String :=
  s!"`{r.methodText} {r.path}` (handler `{privateToUserName r.handler}`)"

/-- `seg` with its kind, once the handler's arguments are known. -/
private meta def resolveSeg (handler : Name) (path : String) (args : List (Name × CaptureKind)) :
    RawSeg → Except String PathSeg
  | .lit seg => .ok seg
  | .capture name =>
    match args.find? (·.1 == Name.mkSimple name) with
    | some (_, kind) => .ok (.capture name kind)
    | none =>
      .error
        s!"path `{path}` captures `{name}`, but handler \
      `{privateToUserName handler}` has no argument named `{name}`."

/-- What `readHandler` finds in a handler's signature. -/
private meta structure Signature where
  /-- The arguments that captures fill, in order, with their kinds. -/
  args : List (Name × CaptureKind)
  /-- All the handler's arguments after the access value, in order. -/
  callArgs : List Name
  /-- The arguments that query parameters fill, in order. -/
  queries : List Name
  /-- The types of the query arguments, in order, if each has a `LawfulQuery` instance. -/
  queryTypes? : Option (List Term)
  /-- The argument that the request body fills, if there is one. -/
  body? : Option Name
  key? : Option Name
  ifMatch? : Option Name
  ifAbsent? : Option Name
  after? : Option Name
  /-- Whether the handler takes a `Member`, so the row needs one. -/
  member : Bool

/-- Whether `cls type` has an instance. -/
private meta def hasInstance (cls : Name) (type : Expr) : MetaM Bool := do
  try
    return (← trySynthInstance (← mkAppM cls #[type])) matches .some _
  catch _ =>
    return false

/-- Whether `result` is a page that a cursor continues, which a handler with an `After` returns. -/
private meta def hasToPaged (result : Expr) : MetaM Bool := do
  try
    let item ← mkFreshExprMVar (mkSort Level.one)
    let position ← mkFreshExprMVar (mkSort Level.one)
    let cls := mkApp3 (mkConst ``Espal.ToPaged [← getDecLevel result]) result item position
    return (← trySynthInstance cls) matches .some _
  catch _ =>
    return false

/-- Whether `type` has a `LawfulQuery` instance, with the `ToQuery` instance it needs. -/
private meta def hasLawfulQuery (type : Expr) : MetaM Bool := do
  try
    let cls ← mkAppOptM ``Espal.LawfulQuery #[type, none, none]
    return (← trySynthInstance cls) matches .some _
  catch _ =>
    return false

/-- Reads the handler's signature. It checks the access value and sorts each later argument into a
capture or the body. It also checks that the body and the result have the instances they need. -/
private meta def readHandler (handler : Name) (captures : List String) (path methodText : String) :
    TermElabM Signature := do
  let shown := privateToUserName handler
  let noAccess := m!"handler `{shown}` takes no access value, so nothing says who may call \
    it.\nAdd `(_ : Public)` as its first argument for a public endpoint, or `(member : Member)` \
    for one that needs a member."
  let info ← getConstInfo handler
  forallTelescope info.type fun xs result => do
    let some access := xs[0]?
      | throwError noAccess
    let accessType ← inferType access
    let member ← withReducible (isDefEq accessType (mkConst ``Espal.Member))
    unless member do
      unless ← withReducible (isDefEq accessType (mkConst ``Espal.Public)) do
        throwError noAccess
    let decls ← xs.mapM fun x => getFVarLocalDecl x
    let isLink (decl : LocalDecl) : Bool :=
      decl.binderInfo.isInstImplicit &&
        (decl.type.isAppOf ``Espal.LinkTo || decl.type.isAppOf ``Espal.PathTo)
    for decl in decls do
      unless decl.binderInfo.isExplicit || isLink decl do
        throwError m!"handler `{shown}` takes `{decl.userName}` as an implicit argument, which \
          an `api` row has no way to fill."
    let mut args := #[]
    let mut callArgs := #[]
    let mut queries := #[]
    let mut queryTypes? : Option (Array Term) := some #[]
    let mut body? : Option (Name × Expr) := none
    let mut key? : Option Name := none
    let mut ifMatch? : Option Name := none
    let mut ifAbsent? : Option Name := none
    let mut after? : Option Name := none
    for decl in decls[1:] do
      if isLink decl then
        continue
      let name := decl.userName.eraseMacroScopes
      callArgs := callArgs.push name
      if captures.contains name.toString then
        let kind ←
          if ← withReducible (isDefEq decl.type (mkConst ``Nat)) then pure CaptureKind.nat
          else if ← withReducible (isDefEq decl.type (mkConst ``String)) then
            pure CaptureKind.string
          else
            throwError m!"handler `{shown}` takes `{name} : {decl.type}`, but a path capture \
              fills only a `Nat` or `String` argument."
        args := args.push (name, kind)
      else if ← withReducible (isDefEq decl.type (mkConst ``Espal.IdempotencyKey)) then
        if let some first := key? then
          throwError m!"handler `{shown}` takes `{first}` and `{name}` as idempotency keys, and \
            a request sends one `Idempotency-Key` header."
        unless ["POST", "PUT", "PATCH"].contains methodText do
          throwError m!"handler `{shown}` takes the idempotency key `{name}`, which the \
            `Idempotency-Key` header fills.\nOnly a POST, PUT or PATCH row takes one, and this \
            row is {methodText}."
        key? := some name
      else if ← withReducible (isDefEq decl.type (mkConst ``Espal.IfMatch)) then
        if let some first := ifMatch? then
          throwError m!"handler `{shown}` takes `{first}` and `{name}` as `IfMatch` values, and \
            a request states one `If-Match` precondition."
        unless ["POST", "PUT", "PATCH", "DELETE"].contains methodText do
          throwError m!"handler `{shown}` takes `{name} : IfMatch`, which the `If-Match` header \
            fills.\nOnly a POST, PUT, PATCH or DELETE row takes one, and this row is \
            {methodText}."
        ifMatch? := some name
      else if ← withReducible (isDefEq decl.type (mkConst ``Espal.IfAbsent)) then
        if let some first := ifAbsent? then
          throwError m!"handler `{shown}` takes `{first}` and `{name}` as `IfAbsent` values, and \
            a request states one `If-None-Match` precondition."
        unless ["POST", "PUT", "PATCH"].contains methodText do
          throwError m!"handler `{shown}` takes `{name} : IfAbsent`, which the `If-None-Match` \
            header fills.\nOnly a POST, PUT or PATCH row takes one, and this row is {methodText}."
        ifAbsent? := some name
      else if (← whnfR decl.type).isAppOf ``Espal.After then
        if let some first := after? then
          throwError m!"handler `{shown}` takes `{first}` and `{name}` as `After` values, and a \
            request sends one cursor."
        unless methodText == "GET" || methodText == "HEAD" do
          throwError m!"handler `{shown}` takes `{name} : After`, which the request's cursor \
            fills.\nOnly a GET or HEAD row takes one, and this row is {methodText}."
        after? := some name
      else if ← hasInstance ``Espal.FromQuery decl.type then
        queries := queries.push name
        if ← hasLawfulQuery decl.type then
          let type ← withOptions (pp.fullNames.set · true) (PrettyPrinter.delab decl.type)
          queryTypes? := queryTypes?.map (·.push type)
        else
          queryTypes? := none
      else if let some (first, _) := body? then
        throwError m!"handler `{shown}` takes `{first}` and `{name}`, and path `{path}` has no \
          capture for either. A handler reads at most one argument from the request body."
      else
        body? := some (name, decl.type)
    if let (some allowed, some mark) := (ifMatch?, ifAbsent?) then
      throwError m!"handler `{shown}` takes `{allowed} : IfMatch` and `{mark} : IfAbsent`, and an \
        `api` row checks one of the two headers."
    if let some (name, type) := body? then
      unless ["POST", "PUT", "PATCH"].contains methodText do
        throwError m!"handler `{shown}` takes `{name}`, but path `{path}` has no capture \
          `:{name}`, so `{name}` would be the request body.\nOnly a POST, PUT or PATCH row takes \
          a body, and this row is {methodText}."
      unless ← hasInstance ``Espal.FromBody type do
        throwError m!"handler `{shown}` takes the request body as `{name} : {type}`, which has \
          no `FromBody` instance.\nDerive one with `deriving Json`."
    if result.hasAnyFVar fun f => xs.contains (.fvar f) then
      throwError m!"handler `{shown}` has a result type that depends on its arguments, so it \
        has no single reply type."
    if let some name := after? then
      unless ← hasToPaged result do
        throwError m!"handler `{shown}` takes `{name} : After` and returns `{result}`.\nA handler \
          that takes an `After` returns a `Paged`, alone or in `Eff` or `Fails`."
    else unless ← hasInstance ``Espal.ToAnswer result do
      throwError m!"handler `{shown}` returns `{result}`, which has no `ToReply` instance.\n\
        Return `Text` for plain text, or a type that derives `Json`."
    let sig : Signature :=
      { args := args.toList, callArgs := callArgs.toList, queries := queries.toList
        queryTypes? := queryTypes?.map (·.toList), body? := body?.map (·.1), key?, ifMatch?, ifAbsent?, after?, member }
    return sig

/-- The syntax of `seg` as a `Routing.PathSeg` literal. -/
private meta def segSyntax {m : Type → Type} [Monad m] [MonadQuotation m] : PathSeg → m Term
  | .lit s _ => `(Routing.PathSeg.lit $(quote s))
  | .capture name .nat => `(Routing.PathSeg.capture $(quote name) .nat)
  | .capture name .string => `(Routing.PathSeg.capture $(quote name) .string)

/-- The captures of `segs`, in path order, with their kinds. -/
private meta def captures (segs : List PathSeg) : List (String × CaptureKind) :=
  segs.filterMap fun
    | .capture name kind => some (name, kind)
    | .lit _ _ => none

/-- `x` as a `fun` binder. -/
private meta def funBinder (x : Ident) : TSyntax ``Lean.Parser.Term.funBinder :=
  ⟨x.raw⟩

/-- The syntax of a capture kind's type. -/
private meta def kindType : CaptureKind → Term
  | .nat => mkCIdent ``Nat
  | .string => mkCIdent ``String

/-- The `Args` value for `segs`, built from variables named after its captures. -/
private meta def argsSyntax {m : Type → Type} [Monad m] [MonadQuotation m] (segs : List PathSeg) :
    m Term := do
  (captures segs).foldrM (init := ← `(())) fun (name, _) acc =>
      `(($(mkIdent (Name.mkSimple name)), $acc))

/-- The name that binds the member of a members-only row, which no argument of the handler
takes. -/
private meta def memberIdent (r : Row) : Ident :=
  mkIdent (Name.mkSimple (if r.callArgs.contains `member then "member'" else "member"))

/-- The access value that the handler of `r` is called with. -/
private meta def accessSyntax {m : Type → Type} [Monad m] [MonadQuotation m] (r : Row) : m Term :=
  if r.member then pure (memberIdent r) else `({})

/-- The endpoint for the handler of `r`. Its variables take the names of the handler's arguments,
and a body argument is bound by the function that `Endpoint.ofBody` takes. -/
private meta def endpointSyntax {m : Type → Type} [Monad m] [MonadQuotation m] (r : Row) : m Term :=
  do
  let callArgs : Array Term := r.callArgs.toArray.map fun n => mkIdent n
  let call ← `($(mkCIdent r.handler) $(← accessSyntax r) $callArgs*)
  if
      r.queries.isEmpty && r.key?.isNone && r.ifMatch?.isNone && r.ifAbsent?.isNone &&
        r.after?.isNone then
    match r.body? with
    | none =>
      if r.methodText == "GET" || r.methodText == "HEAD" then
        `(Espal.Endpoint.ofRead $call)
      else
        `(Espal.Endpoint.ofValue $call)
    | some body =>
      `(Espal.Endpoint.ofBody fun $(funBinder (mkIdent body)) => $call)
  else
    let query ← `(query)
    let head ← `(head)
    let decode ← `(decode)
    let pager ← `(pager)
    let mut reply ← `(Espal.ToAnswer.answer $call)
    if let some after := r.after? then
      let segs : Array Term ← r.segs.toArray.mapM segSyntax
      let path ← `(Espal.Route.pathOf [$segs,*] $(← argsSyntax r.segs))
      let tenant ←
        if r.member then
          `(some (Espal.Member.tenant $(memberIdent r)))
        else
          `(none)
      reply ←
        `(Espal.Paging.answer $pager $tenant $path $query fun $(funBinder (mkIdent after)) =>
              Espal.ToPaged.run $call)
    if let some body := r.body? then
      reply ← `($decode fun $(funBinder (mkIdent body)) => $reply)
    for q in r.queries.reverse do
      reply ← `(Espal.withQuery $query $(quote q.toString) fun $(funBinder (mkIdent q)) => $reply)
    if let some allowed := r.ifMatch? then
      reply ← `(Espal.withIfMatch $head fun $(funBinder (mkIdent allowed)) => $reply)
    if let some mark := r.ifAbsent? then
      reply ← `(Espal.withIfAbsent $head fun $(funBinder (mkIdent mark)) => $reply)
    if r.methodText == "GET" || r.methodText == "HEAD" then
      reply ← `(Espal.withIfNoneMatch $head $reply)
    if let some key := r.key? then
      reply ← `(Espal.withKey $(quote r.scope) $head fun $(funBinder (mkIdent key)) => $reply)
    match r.body? with
    | none =>
      if r.after?.isSome then
        `(Espal.Endpoint.paged fun $pager $query $head => $reply)
      else
        `(Espal.Endpoint.noBody fun $query $head => $reply)
    | some _ =>
      `(Espal.Endpoint.ofQueryBody fun $query $head $decode => $reply)

/-- The table row for the handler of `r`, which is its endpoint behind the guard its access value
asks for. -/
private meta def guardedSyntax {m : Type → Type} [Monad m] [MonadQuotation m] (r : Row) : m Term :=
  do
  let endpoint ← endpointSyntax r
  if r.member then
    `(Espal.Guarded.member fun $(funBinder (memberIdent r)) => $endpoint)
  else
    `(Espal.Guarded.open $endpoint)

/-- `links_to% h` is the type of the `LinkTo` instance that the `api` command declares for the
handler `h`. A handler that links to `h` takes it as an instance argument, `[links_to% h]`. -/
syntax (name := linksTo) "links_to% " ident : term

/-- Reads the link's argument types from the handler's signature. They are its explicit arguments
after the access value whose types have a `FromQuery` instance, which leaves out a body. -/
@[term_elab linksTo]
public meta def elabLinksTo : Term.TermElab := fun stx _ => do
  let `(links_to% $handlerId:ident) := stx
    | throwUnsupportedSyntax
  let handler ← realizeGlobalConstNoOverloadWithInfo handlerId
  let info ← getConstInfo handler
  let fnType ←
    forallTelescope info.type fun xs _ => do
        let mut kept : Array Expr := #[]
        for x in xs.extract 1 xs.size do
          let decl ← getFVarLocalDecl x
          if decl.binderInfo.isExplicit && (← hasInstance ``Espal.FromQuery decl.type) then
            kept := kept.push decl.type
        return kept.foldr (fun type acc => mkForall `_ .default type acc) (mkConst ``Espal.Link)
  mkAppOptM ``Espal.LinkTo #[none, mkConst handler, fnType]

/-- What the route report shows for one row of a table. -/
meta structure RouteInfo where
  /-- The method as the row writes it, such as `GET`. -/
  method : String
  /-- The path as the row writes it. -/
  path : String
  /-- The handler. -/
  handler : Name
  /-- The row's limit on database statements. -/
  limit : Nat
  deriving Inhabited

/-- The rows of each table that an `api` command declared, by the table's name. -/
meta initialize routeInfoExt :
  SimplePersistentEnvExtension (Name × Array RouteInfo) (NameMap (Array RouteInfo)) ←
  registerSimplePersistentEnvExtension
      { addEntryFn := fun tables (name, rows) => tables.insert name rows
        addImportedFn := fun imported =>
          imported.foldl (init := {}) fun tables entries =>
            entries.foldl (init := tables) fun tables (name, rows) => tables.insert name rows }

/-- `#routes Name` lists the rows of the `api` table `Name`: each row's method, path and handler,
the most database statements its handler can send, and the row's limit. A handler that returns a
plain value sends none and shows `-`. -/
syntax (name := routesCmd) "#routes " ident : command

/-- `text` padded with spaces to `width`. -/
private meta def padTo (text : String) (width : Nat) : String :=
  text ++ String.ofList (List.replicate (width - text.length) ' ')

/-- The `#routes` command. -/
@[command_elab routesCmd]
public meta def elabRoutes : CommandElab := fun stx => do
  let `(command| #routes $tableId:ident) := stx
    | throwUnsupportedSyntax
  let table ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo tableId
  let some rows := (routeInfoExt.getState (← getEnv)).find? table
    |
    throwErrorAt
        tableId m!"`{privateToUserName table}` isn't a table that an `api` command \
        declared."
  let lines ←
    rows.mapM fun row => do
        let budget ← liftTermElabM <| liftM <| Espal.Budget.stated? row.handler
        let handler := toString (privateToUserName row.handler).eraseMacroScopes
        let budgetText := (budget.map toString).getD "-"
        pure (row.method, row.path, handler, budgetText, toString row.limit)
  let width (pick : String × String × String × String × String → String) (title : String) : Nat :=
    lines.foldl (init := title.length) fun widest line => max widest (pick line).length
  let methodWidth := width (·.1) "method"
  let pathWidth := width (·.2.1) "path"
  let handlerWidth := width (·.2.2.1) "handler"
  let budgetWidth := width (·.2.2.2.1) "budget"
  let render (line : String × String × String × String × String) : String :=
    s!"{padTo line.1 methodWidth}  {padTo line.2.1 pathWidth}  {padTo line.2.2.1 handlerWidth}  \
      {padTo line.2.2.2.1 budgetWidth}  {line.2.2.2.2}"
  let header := render ("method", "path", "handler", "budget", "limit")
  logInfo ("\n".intercalate (header :: (lines.map render).toList))

elab_rules : command
  | `(command| api $apiId:ident $[(limit := $tableLimit?:num)]? where $rows*) => do
    let apiName := apiId.getId
    let mut parsed : Array Row := #[]
    for row in rows do
      let `(apiRoute| $methodId:ident $pathLit:str => $handlerId:ident $[limit $rowLimit?:num]?) := row
        | throwUnsupportedSyntax
      let methodText := methodId.getId.toString
      let some (_, method) := methods.find? (·.1 == methodText)
        | throwErrorAt methodId m!"`{methodText}` is not a method an `api` row accepts. Use \
            GET, HEAD, POST, PUT, PATCH, DELETE or OPTIONS."
      let path := pathLit.getString
      let raw ← match parsePath path with
        | .ok raw => pure raw
        | .error msg => throwErrorAt pathLit msg
      let handler ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo handlerId
      if parsed.any (·.handler == handler) then
        throwErrorAt handlerId m!"handler `{privateToUserName handler}` appears twice in \
          `api {apiName}`, so a link to it would be ambiguous."
      let captureNames := raw.filterMap fun | .capture n => some n | .lit _ => none
      let sig ← withRef handlerId <| liftTermElabM <|
        readHandler handler captureNames path methodText
      let segs ← match raw.mapM (resolveSeg handler path sig.args) with
        | .ok segs => pure segs
        | .error msg => throwErrorAt pathLit msg
      parsed := parsed.push
        { ref := row, limit? := rowLimit?.map (·.getNat), methodText, method, path, handler, segs
          args := sig.args
          callArgs := sig.callArgs, queries := sig.queries, queryTypes? := sig.queryTypes?
          body? := sig.body?, key? := sig.key?, ifMatch? := sig.ifMatch?
          ifAbsent? := sig.ifAbsent?
          after? := sig.after?
          member := sig.member }
    -- The check `linksDisjoint` makes, run here so the error names both routes.
    let rowsArr := parsed
    for hj : j in [0:rowsArr.size] do
      for hi : i in [j+1:rowsArr.size] do
        let earlier := rowsArr[j]
        let later := rowsArr[i]
        if earlier.method == later.method && overlaps earlier.segs later.segs then
          throwErrorAt later.ref m!"{earlier.display} accepts links built for the later \
            route {later.display}.\nThose links would reach the wrong handler. Change one of \
            the two paths."
    -- Every handler that returns a program has a proved statement budget within its limit: the
    -- row's own, else the table's, else the `espal.statementLimit` option.
    let options ← getOptions
    let tableLimit :=
      match tableLimit? with
      | some n => n.getNat
      | none => Espal.Budget.statementLimit.get options
    for r in rowsArr do
      let rowLimit := r.limit?.getD tableLimit
      withRef r.ref <| liftTermElabM <| liftM <| Espal.Budget.ensure r.handler rowLimit
      -- A `GET` or `HEAD` row's handler must leave the database as it was.
      if r.methodText == "GET" || r.methodText == "HEAD" then
        withRef r.ref <| liftTermElabM <| liftM <| Espal.Budget.ensureReads r.handler
      -- Hovering a row's path shows the handler's proved budget.
      if (← getEnv).contains (r.handler ++ `budget) then
        if let `(apiRoute| $_:ident $pathLit:str => $_:ident $[limit $_:num]?) := r.ref then
          liftTermElabM <| Term.addTermInfo' pathLit (← mkConstWithLevelParams (r.handler ++ `budget))
    -- The `PathTo` and `LinkTo` instances come before the table, so a handler in it can take one
    -- as an instance argument and link to another row.
    for r in rowsArr do
      let segs : Array Term ← r.segs.toArray.mapM segSyntax
      let segsTerm ← `([$segs,*])
      let argsTerm ← argsSyntax r.segs
      let binders : Array Ident := r.args.toArray.map fun (n, _) => mkIdent n
      let pathType ← r.args.foldrM (init := ← `(List String)) fun (_, kind) acc =>
        `($(kindType kind) → $acc)
      let pathFn ← if binders.isEmpty then `(Espal.Route.pathOf $segsTerm $argsTerm)
        else `(fun $(binders.map funBinder)* => Espal.Route.pathOf $segsTerm $argsTerm)
      let handlerIdent := mkCIdent r.handler
      let instName := mkIdentFrom apiId (apiName ++ (`instPathTo).appendAfter
        (lastComponent r.handler).capitalize)
      elabCommand <| ← `(command|
        instance $instName:ident : Espal.PathTo $handlerIdent $pathType := ⟨$pathFn⟩)
      let some queryTypes := r.queryTypes?
        | continue
      let linkArgs :=
        r.callArgs.filter fun n => some n != r.body? && some n != r.key? && some n != r.ifMatch? &&
          some n != r.ifAbsent? &&
          some n != r.after?
      let linkTypes : List Term := linkArgs.map fun n =>
        match r.args.find? (·.1 == n), (r.queries.zip queryTypes).find? (·.1 == n) with
        | some (_, kind), _ => kindType kind
        | none, some (_, type) => type
        | none, none => mkCIdent ``Unit
      let linkIdents : Array Ident := linkArgs.toArray.map fun n => mkIdent n
      let linkType ← linkTypes.foldrM (init := ← `(Espal.Link)) fun type acc => `($type → $acc)
      let noQuery ← `(([] : Espal.Query))
      let queryTerm ← r.queries.foldrM (init := noQuery) fun q acc =>
        `(Espal.Query.with $(quote q.toString) $(mkIdent q) $acc)
      let link ← `((⟨Espal.Route.pathOf $segsTerm $argsTerm, $queryTerm⟩ : Espal.Link))
      let linkFn ← if linkIdents.isEmpty then pure link
        else `(fun $(linkIdents.map funBinder)* => $link)
      let linkInst := mkIdentFrom apiId (apiName ++ (`instLinkTo).appendAfter
        (lastComponent r.handler).capitalize)
      elabCommand <| ← `(command|
        instance $linkInst:ident : Espal.LinkTo $handlerIdent $linkType := ⟨$linkFn⟩)
    -- `def Name`, an `Api` with the routes. The kernel checks `keysDisjoint`, which
    -- `keysDisjoint_map_routeKey` turns into `linksDisjoint`.
    let routeTerms ← rowsArr.mapM fun r => liftTermElabM do
      let segs : Array Term ← r.segs.toArray.mapM segSyntax
      let caps : Array Ident :=
        (captures r.segs).toArray.map fun (n, _) => mkIdent (Name.mkSimple n)
      let body ← guardedSyntax r
      let handlerTerm ← if caps.isEmpty then pure body
        else `(fun $(caps.map funBinder)* => $body)
      `({ method := $(mkCIdent r.method), segs := [$segs,*], handler := $handlerTerm :
          Routing.Route Espal.Guarded })
    elabCommand <| ← `(command|
      def $apiId :=
        ({ routes := [$routeTerms,*]
           links_disjoint := by
            rw [← Espal.Route.keysDisjoint_map_routeKey]
            decide +kernel } : Espal.Api Espal.Guarded))
    -- The rows, for `#routes`.
    let declared ← liftCoreM <| realizeGlobalConstNoOverload apiId
    modifyEnv fun env =>
      routeInfoExt.addEntry env
        (declared,
          rowsArr.map fun r =>
            { method := r.methodText, path := r.path, handler := r.handler
              limit := r.limit?.getD tableLimit })
    -- The theorems for `pathTo` and `linkTo`, for each handler.
    for hidx : idx in [0:rowsArr.size] do
      let r := rowsArr[idx]
      let segs : Array Term ← r.segs.toArray.mapM segSyntax
      let segsTerm ← `([$segs,*])
      let argsTerm ← argsSyntax r.segs
      let binders : Array Ident := r.args.toArray.map fun (n, _) => mkIdent n
      let binderTerms : Array Term := binders.map (·)
      let handlerIdent := mkCIdent r.handler
      let explicitBinders ← r.args.toArray.mapM fun (n, kind) =>
        `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(kindType kind)))
      let linkableBinders ← (captures r.segs).toArray.filterMapM fun (n, kind) =>
        match kind with
        | .string => some <$>
            `(Lean.Parser.Term.bracketedBinderF|
              ($(mkIdent (Name.mkSimple s!"h_{n}")) :
                Routing.unlinkable $(mkIdent (Name.mkSimple n)) = false))
        | .nat => pure none
      let idxLit := Syntax.mkNumLit (toString idx)
      let stmt ← `(Routing.matchTable (Espal.Api.routes $apiId) $(mkCIdent r.method)
            (Espal.pathTo $handlerIdent $binderTerms*) =
          some (⟨$(mkCIdent r.method), $segsTerm⟩, $(← guardedSyntax r)))
      -- The proof applies `Api.matchTable_pathOf` at index `idx`, and its type matches `stmt`
      -- only once `routes[idx]` unfolds. The elaborator unfolds it a step at a time, which took
      -- most of a second at index 199, so the kernel checks the proof instead.
      let isPublic := (← getScope).isPublic
      liftTermElabM do
        let table ← Term.elabTerm apiId none
        let some α := (← inferType table).app1? ``Espal.Api
          | throwError "`{apiName}` is not an `Espal.Api`."
        let some tableName := table.constName?
          | throwError "`{apiName}` is not a constant."
        let declName := tableName ++ Name.mkSimple s!"pathTo_{lastComponent r.handler}"
        Term.elabBinders (explicitBinders ++ linkableBinders) fun xs => do
          let type ← Term.elabType stmt
          let segs ← Term.elabTerm segsTerm (← mkAppM ``List #[mkConst ``PathSeg])
          let args ← Term.elabTermEnsuringType argsTerm (← mkAppM ``Espal.Route.Args #[segs])
          let hl ← Term.elabTermEnsuringType (← `(by simp [Espal.Route.Linkable, *]))
            (← mkAppM ``Espal.Route.Linkable #[segs, args])
          let len ← mkAppM ``List.length #[← mkAppM ``Espal.Api.routes #[table]]
          let i ← Term.elabTermEnsuringType (← `(⟨$idxLit, by decide +kernel⟩))
            (← mkAppM ``Fin #[len])
          Term.synthesizeSyntheticMVarsNoPostponing
          let level ← getDecLevel α
          let proof :=
            mkAppN (mkConst ``Espal.Api.matchTable_pathOf [level]) #[α, table, i, args, hl]
          let type ← instantiateMVars (← mkForallFVars xs type)
          let value ← instantiateMVars (← mkLambdaFVars xs proof)
          withExporting (isExporting := isPublic) <|
            addDecl (.thmDecl { name := declName, levelParams := [], type, value })
          addDeclarationRangesFromSyntax declName r.ref
      -- The `linkTo` theorem, when every query argument can be written back. A paged row has
      -- none, since its reply depends on the server's pager.
      if r.after?.isSome then
        continue
      let some queryTypes := r.queryTypes?
        | continue
      let linkArgs :=
        r.callArgs.filter fun n => some n != r.body? && some n != r.key? && some n != r.ifMatch? &&
          some n != r.ifAbsent? &&
          some n != r.after?
      let linkTypes : List Term := linkArgs.map fun n =>
        match r.args.find? (·.1 == n), (r.queries.zip queryTypes).find? (·.1 == n) with
        | some (_, kind), _ => kindType kind
        | none, some (_, type) => type
        | none, none => mkCIdent ``Unit
      let linkIdents : Array Ident := linkArgs.toArray.map fun n => mkIdent n
      let linkTerms : Array Term := linkIdents.map (·)
      let noQuery ← `(([] : Espal.Query))
      let queryTerm ← r.queries.foldrM (init := noQuery) fun q acc =>
        `(Espal.Query.with $(quote q.toString) $(mkIdent q) $acc)
      let linkBinders ← (linkArgs.zip linkTypes).toArray.mapM fun (n, type) =>
        `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $type))
      let fresh (base : String) : Ident :=
        mkIdent (Name.mkSimple (if r.callArgs.contains (Name.mkSimple base) then base ++ "'" else base))
      let head := fresh "head"
      let bytes := fresh "bytes"
      let hypTerms : Array Term := (captures r.segs).toArray.filterMap fun (n, kind) =>
        match kind with
        | .string => some (mkIdent (Name.mkSimple s!"h_{n}"))
        | .nat => none
      let supplied ← endpointSyntax { r with queries := [] }
      let pathThm := mkIdentFrom apiId
        (apiName ++ Name.mkSimple s!"pathTo_{lastComponent r.handler}")
      let linkThm := mkIdentFrom r.ref
        (apiName ++ Name.mkSimple s!"linkTo_{lastComponent r.handler}")
      let identity := fresh "identity"
      -- A members-only row answers through `Guarded.reply`, since only `EspalCore.Guarded` can
      -- write the member its handler takes.
      let whoBinders ←
        if r.member then
          pure #[← `(Lean.Parser.Term.bracketedBinderF| ($identity : Espal.Identity))]
        else pure #[]
      let who ← if r.member then `(some $identity) else `(none)
      let expected ←
        if r.member then
          `(Espal.Guarded.reply (Espal.Guarded.member fun $(funBinder (memberIdent r)) => $supplied)
              (some $identity) [] $head $bytes)
        else `(Espal.Endpoint.reply $supplied [] $head $bytes)
      let close ←
        if r.member then
          `(Lean.Parser.Tactic.tacticSeq|
            first
              | (simp only [Option.map_some]; done)
              | (simp only [Option.map_some]
                 congr 1
                 apply Espal.Guarded.reply_member_congr
                 intro _
                 first
                   | rfl
                   | simp [Espal.Endpoint.ofValue, Espal.Endpoint.ofRead, Espal.Endpoint.ofBody,
                       Espal.Endpoint.ofQueryBody, Espal.withQuery]))
        else
          `(Lean.Parser.Tactic.tacticSeq|
            first
              | (simp only [Option.map_some, Espal.Guarded.reply_open]; done)
              | (simp only [Option.map_some, Espal.Guarded.reply_open]
                 first
                   | rfl
                   | simp [Espal.Endpoint.ofValue, Espal.Endpoint.ofRead, Espal.Endpoint.ofBody,
                       Espal.Endpoint.ofQueryBody, Espal.withQuery]))
      let linkProof ←
        `(Lean.Parser.Tactic.tacticSeq|
          have hp : (Espal.linkTo $handlerIdent $linkTerms*).path =
              Espal.pathTo $handlerIdent $binderTerms* := rfl
          have hq : (Espal.linkTo $handlerIdent $linkTerms*).query = $queryTerm := rfl
          rw [hp, hq, $pathThm:ident $binderTerms* $hypTerms*]
          ($close))
      elabCommand <| ← `(command|
        theorem $linkThm:ident $linkBinders:bracketedBinder* $linkableBinders:bracketedBinder*
            $whoBinders:bracketedBinder* ($head : Espal.Head) ($bytes : ByteArray) :
            (Routing.matchTable (Espal.Api.routes $apiId) $(mkCIdent r.method)
                (Espal.linkTo $handlerIdent $linkTerms*).path).map
              (fun m =>
                Espal.Guarded.reply m.2 $who (Espal.linkTo $handlerIdent $linkTerms*).query
                  $head $bytes) =
              some $expected := by $linkProof)

end Espal.ApiCommand
