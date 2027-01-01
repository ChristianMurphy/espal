/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.EffectRun
public import EspalRoute.Api
public import RoutingStd

/-!
# Serving an `api` table

`Api.toHandler` answers an `Espal.Api`'s routes on `Std.Http.Server`, through lean-routing's route
index, and `serve` runs it. A route that takes a body gets the request's bytes, up to `maxBody`.
A longer body gets `413`, and the route's handler doesn't run. A body that doesn't declare the
route's media type gets `415` before the server reads it. A request whose path matches a route
under another method gets `405` with an `Allow` header. `HEAD` answers wherever `GET` does, and
`OPTIONS` answers `204` with `Allow` for any path that has a route. A path that ends in a slash after a
segment gets `404`, and a target that doesn't percent-decode to UTF-8 gets `400`.

Espal's link theorem is stated over lean-routing's `matchTable`. The index finds the same route as
`matchTable`, by `RouteIndex.matchTable_eq`, which lean-routing proves in its tests. `Api.match?`
is `matchTable` without slashed paths, and `Api.toHandler` makes the same check before the index.
-/

@[expose] public section

namespace Espal

universe u
open Routing Std Async Http

/-- The most bytes of a request body that a route reads by default, 1 MiB. -/
def defaultMaxBody : Nat :=
  1048576

/-- The response for `reply`. A status code that HTTP doesn't define answers `500`. A reply with an
empty content type declares none. -/
def Reply.toResponse (reply : Reply) : ContextAsync (Response Body.Any) :=
  let status := (Status.ofCode none reply.status).getD .internalServerError
  let headers :=
    if reply.contentType.isEmpty then reply.headers
    else ("content-type", reply.contentType) :: reply.headers
  let builder :=
    headers.foldl (init := Response.withStatus status) fun builder (name, value) =>
      (builder.header? name value).getD builder
  Engine.stdBytes builder reply.body

/-- Whether every path segment and every query key and value of `target` is valid UTF-8 once
percent-decoded. For a target that isn't, core gives a segment such as `%ff` back undecoded, the
same text that `%25ff` decodes to, and `targetQuery` leaves the pair out. So the server answers
such a request `400` before it reads the path or the query. -/
def decodes (target : RequestTarget) : Bool :=
  target.path.segments.all (·.decode.isSome) &&
    target.query.toArray.all fun (key, value) =>
      key.decode.isSome && (value.map (·.decode.isSome)).getD true

/-- The decoded query of `target`. A key or value that isn't valid UTF-8 once decoded is left
out, which happens for no target that `decodes`. -/
def targetQuery (target : RequestTarget) : Query :=
  target.query.toArray.toList.filterMap fun (key, value) => do
    let key ← key.decode
    let value ←
      match value with
      | some value =>
        value.decode
      | none =>
        some ""
    return (key, value)

/-- The decoded query of `request`. -/
def requestQuery (request : Request Body.Stream) : Query :=
  targetQuery request.line.uri

/-- Runs `program` against the machine, with `database` running its statements, and gives the
response for its reply. A run that fails answers `500` and logs the error. -/
def respond (database : Database) (program : Eff Reply) : ContextAsync (Response Body.Any) := do
  let reply ←
    (try
          program.run database
        catch error =>
          do
            IO.eprintln s!"request failed: {error}"
            pure Reply.internalError :
        Async Reply)
  reply.toResponse

/-- The parts of `request`'s headers that an endpoint reads. -/
def requestHead (request : Request Body.Stream) : Head :=
  let headers := request.line.headers
  { contentType := (headers.get? .contentType).map (·.value)
    idempotencyKeys := ((headers.getAll? (.mk "idempotency-key")).getD #[]).toList.map (·.value)
    ifMatch := ((headers.getAll? (.mk "if-match")).getD #[]).toList.map (·.value)
    ifNoneMatch := ((headers.getAll? (.mk "if-none-match")).getD #[]).toList.map (·.value)
    authorization := ((headers.getAll? (.mk "authorization")).getD #[]).toList.map (·.value) }

/-- The response of `endpoint` to `request`. A route that takes a body reads at most `maxBody`
bytes of it. -/
def Endpoint.answer (endpoint : Endpoint) (maxBody : Nat) (database : Database)
    (pager : Option Pager) (request : Request Body.Stream) : ContextAsync (Response Body.Any) :=
  let head := requestHead request
  match endpoint.refusal? head.contentType, endpoint with
  | some refusal, _ => refusal.toResponse
  | none, .noBody run => respond database (run (requestQuery request) head)
  | none, .paged run => respond database (run pager (requestQuery request) head)
  | none, .withBody _ run => do
    match ← Engine.stdRead request.body maxBody with
    | .ok bytes =>
      respond database (run (requestQuery request) head bytes)
    | .tooLarge =>
      Reply.tooLarge.toResponse

/-- The response of the row to `request`. `authenticate` runs for a members-only route, against the
database of no tenant. A request it gives no identity gets `401`. Any other request reaches the
row's endpoint, which runs against the database of the identity's tenant. -/
def Guarded.answer (guarded : Guarded) (authenticate : Authenticate) (maxBody : Nat)
    (database : Option Tenant → Database) (pager : Option Pager) (request : Request Body.Stream) :
    ContextAsync (Response Body.Any) := do
  let admitted ←
    (try
          (guarded.admit authenticate (requestHead request)).run (database none)
        catch error =>
          do
            IO.eprintln s!"request failed: {error}"
            pure (.error Reply.internalError) :
        Async (Except Reply (Option Identity)))
  match admitted with
  | .error reply =>
    reply.toResponse
  | .ok identity =>
    (guarded.endpoint identity).answer maxBody (database (identity.map (·.tenant))) pager request

/-- The methods in the `Allow` header for `path`: the ones `t` answers, and `OPTIONS`, which the
server answers for any path that has a route. -/
def Api.allowText {α : Type u} (t : Api α) (path : List String) : List String :=
  ((t.allowed path).filter (fun method => !(method == Method.options)) ++ [Method.options]).map
    toString

/-- The answer to a request that no route answers. `OPTIONS` for a path with a route gets `204`
with the path's methods in `Allow`. Any other method for such a path gets `405` with the same
header, and a path with no route gets `404 Not Found`. -/
def Api.unmatched {α : Type u} (t : Api α) : Result .std := fun request =>
  let path := decodedPath request.line.uri
  if (t.allowed path).isEmpty then defaultNotFound request
  else
    if request.line.method == .options then (Reply.options (t.allowText path)).toResponse
    else (Reply.methodNotAllowed (t.allowText path)).toResponse

/-- The handler that answers `t`'s routes, and answers any other request with `Api.unmatched`. A
target that doesn't decode gets `400`. A slashed path gets `404` as `Api.match?` gives it, before
lean-routing's index, which would accept it, sees the request. A `HEAD` request runs its own row,
or else the `GET` row as `Api.route?` gives it.

The response to `HEAD` still holds the body here. `Std.Http.Server` leaves the body's bytes out
for a `HEAD` request and sends its size as `Content-Length`, which is the size `GET` would send. -/
def Api.toHandler (t : Api Guarded) (maxBody : Nat := defaultMaxBody)
    (database : Option Tenant → Database := fun _ => .none) (authenticate : Authenticate := .none)
    (pager : Option Pager := none) : StatelessHandler .std :=
  let routes := (t.map fun guarded => guarded.answer authenticate maxBody database pager).index
  .ofFn fun request =>
    let asGet := { request with line := { request.line with method := .get } }
    let isHead := request.line.method == .head
    let found :=
      if isHead then (respond? routes request).orElse fun _ => respond? routes asGet
      else respond? routes request
    if !decodes request.line.uri then Reply.badTarget.toResponse
    else
      if slashed (decodedPath request.line.uri) then t.unmatched request
      else found.getD (t.unmatched request)

/-- Serves `t` on `addr` until the server shuts down. -/
def serve (t : Api Guarded) (addr : Net.SocketAddress) (config : Http.Config := {})
    (maxBody : Nat := defaultMaxBody) (database : Option Tenant → Database := fun _ => .none)
    (authenticate : Authenticate := .none) (pager : Option Pager := none) : IO Unit :=
  Async.block do
    let server ← Server.serve addr (t.toHandler maxBody database authenticate pager) config
    server.waitShutdown

end Espal
