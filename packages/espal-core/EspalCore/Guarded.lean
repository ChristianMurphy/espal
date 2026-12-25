/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Reply
public import EspalCore.Tenant

/-!
# Members-only routes

A handler whose first argument is a `Member` answers only a request that names one. A `Member`
holds a tenant and a subject, and its constructor is private to this module, so a handler can't
write one.

An `Authenticate` reads a request's head and gives the `Identity` the request names, or none. A
`Guarded` is a table row, either an endpoint anyone may call or a route that needs a member.
`Guarded.admit` is the one place a `Member` is built. It runs the `Authenticate` for a members-only
route, answers `401` when no identity comes back, and otherwise gives the tenant and the endpoint.
The server runs the endpoint against that tenant's database.

`Guarded.admit_refused` shows that a request with no identity gets `401` and no handler.
`Guarded.admit_member` shows that the handler gets the identity's tenant and subject.
`Guarded.admit_open` shows that an open endpoint never authenticates.

`Guarded.admit` and `Guarded.reply` take any `Authenticate` or `Identity`. Code that calls them
with one of its own runs a members-only route as whoever it names. The private constructor stops a
handler from writing a `Member`, and no theorem says that only the server admits one.
-/

@[expose] public section

namespace Espal

/-- Who a request is from and whose rows it may touch. Anyone may write one, and it gives no
access until an `Authenticate` returns it. -/
structure Identity where
  /-- Whose rows the request may touch. -/
  tenant : Tenant
  /-- Who the request is from. -/
  subject : String
  deriving Repr

/-- The access value of an endpoint that only a member may call. -/
structure Member where private mk ::
  /-- Whose rows the request may touch. -/
  tenant : Tenant
  /-- Who the request is from. -/
  subject : String

/-- Reads the identity that a request names from its head, or none. -/
abbrev Authenticate : Type 1 :=
  Head → Eff (Option Identity)

/-- The `Authenticate` of a server with no members. Every members-only route answers `401`. -/
def Authenticate.none : Authenticate := fun _ => pure Option.none

/-- A table row. -/
inductive Guarded where
  /-- An endpoint anyone may call. -/
  | «open» (endpoint : Endpoint)
  /-- A route that needs a member. -/
  | member (route : Member → Endpoint)

/-- The member that an identity names. Only this module can call it. -/
private def Member.ofIdentity (identity : Identity) : Member :=
  Member.mk identity.tenant identity.subject

/-- Decides whether a request with `head` may reach the row. An open endpoint is admitted as
nobody, and `authenticate` doesn't run. A members-only route is admitted as the identity that
`authenticate` gives, and refused with `401` when it gives none. -/
def Guarded.admit (guarded : Guarded) (authenticate : Authenticate) (head : Head) :
    Eff (Except Reply (Option Identity)) :=
  match guarded with
  | .open _ => pure (.ok Option.none)
  | .member _ => do
    match ← authenticate head with
    | Option.none =>
      pure (.error Reply.unauthorized)
    | some identity =>
      pure (.ok (some identity))

/-- The endpoint that answers a request admitted as `identity`, or as nobody. A members-only route
answers `401` to nobody. -/
@[no_expose]
def Guarded.endpoint (guarded : Guarded) (identity : Option Identity) : Endpoint :=
  match guarded, identity with
  | .open endpoint, _ => endpoint
  | .member route, some identity => route (Member.ofIdentity identity)
  | .member _, Option.none => .noBody fun _ _ => pure Reply.unauthorized

/-- The program that answers a request to the row, as `identity` or as nobody. Tests and link
theorems read a row this way, with no server. -/
def Guarded.reply (guarded : Guarded) (identity : Option Identity) (query : Query) (head : Head)
    (body : ByteArray) : Eff Reply :=
  (guarded.endpoint identity).reply query head body

/-- `reply` on a server whose pager is `pager`. Only a paged endpoint reads it. -/
def Guarded.replyWith (guarded : Guarded) (identity : Option Identity) (pager : Option Pager)
    (query : Query) (head : Head) (body : ByteArray) : Eff Reply :=
  (guarded.endpoint identity).replyWith pager query head body

/-- With no pager, `replyWith` is `reply`. -/
@[simp]
theorem Guarded.replyWith_none (guarded : Guarded) (identity : Option Identity) (query : Query)
    (head : Head) (body : ByteArray) :
    guarded.replyWith identity none query head body = guarded.reply identity query head body :=
  Endpoint.replyWith_none _ query head body

@[simp]
theorem Guarded.endpoint_open (endpoint : Endpoint) (identity : Option Identity) :
    (Guarded.open endpoint).endpoint identity = endpoint := by simp [Guarded.endpoint]

@[simp]
theorem Guarded.reply_open (endpoint : Endpoint) (identity : Option Identity) (query : Query)
    (head : Head) (body : ByteArray) :
    (Guarded.open endpoint).reply identity query head body = endpoint.reply query head body := by
  simp [Guarded.reply, Guarded.endpoint]

@[simp]
theorem Guarded.reply_member_none (route : Member → Endpoint) (query : Query) (head : Head)
    (body : ByteArray) :
    (Guarded.member route).reply Option.none query head body = pure Reply.unauthorized := by
  simp [Guarded.reply, Guarded.endpoint]

/-- Two members-only routes answer alike when their endpoints answer alike for every member. -/
theorem Guarded.reply_member_congr (first second : Member → Endpoint) (identity : Identity)
    (query query' : Query) (head : Head) (body : ByteArray)
    (alike :
      ∀ member, (first member).reply query head body = (second member).reply query' head body) :
    (Guarded.member first).reply (some identity) query head body =
      (Guarded.member second).reply (some identity) query' head body := by
  simpa [Guarded.reply, Guarded.endpoint] using alike _

/-- An open endpoint is admitted as nobody, and nothing authenticates. -/
theorem Guarded.admit_open (authenticate : Authenticate) (head : Head) (endpoint : Endpoint) :
    (Guarded.open endpoint).admit authenticate head = pure (.ok none) :=
  rfl

/-- A request that names no identity gets `401`, and the route's handler never runs. -/
theorem Guarded.admit_refused (authenticate : Authenticate) (head : Head)
    (route : Member → Endpoint) (world after : World)
    (refused : (authenticate head).eval world = (none, after)) :
    ((Guarded.member route).admit authenticate head).eval world =
      (.error Reply.unauthorized, after) := by
  simp [Guarded.admit, Eff.eval_bind, refused]

/-- A request that names an identity is admitted as that identity, and the route's handler gets a
member with its tenant and subject. -/
theorem Guarded.admit_member (authenticate : Authenticate) (head : Head) (route : Member → Endpoint)
    (world after : World) (identity : Identity)
    (accepted : (authenticate head).eval world = (some identity, after)) :
    ((Guarded.member route).admit authenticate head).eval world = (.ok (some identity), after) ∧
      ∃ member : Member,
        member.tenant = identity.tenant ∧
          member.subject = identity.subject ∧
          (Guarded.member route).endpoint (some identity) = route member :=
  ⟨by simp [Guarded.admit, Eff.eval_bind, accepted], Member.ofIdentity identity, rfl, rfl, by
    simp [Guarded.endpoint]⟩

end Espal
