/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Reply
public import EspalRoute.Link

/-!
# Pages of a list

A handler that lists a collection returns `Page`, with the items and a link to the next page if
one exists. The reply is the one the items answer with on their own. When a next page exists, the
reply also has a `Link` header (RFC 8288) that names it with `rel="next"`.

A handler reads the number of items from a `PageSize` argument, which the `limit` parameter
fills. A handler can't take `links_to%` of itself, so it writes the link to its own next page:

```
def listUsers (_ : Public) (limit : PageSize) (after : Option Nat) : Page User :=
  let users := usersAfter after (limit.val + 1)
  let next := Query.with "limit" limit (Query.with "after" (users[limit.val - 1]?.map (·.id)) [])
  ⟨users.take limit.val, if users.length > limit.val then some ⟨["users"], next⟩ else none⟩
```

A handler that takes an `After` leaves the link to the table. It returns a `Paged`, with the
position where the next page starts, and `Paging.answer` signs that position into the link:

```
def listUsers (_ : Public) (limit : PageSize) (after : After Nat) : Eff (Paged User Nat) := do
  let users ← usersAfter (after.position?.getD 0) (limit.val + 1)
  return ⟨users.take limit.val, if users.length > limit.val then users[limit.val - 1]?.map (·.id) else none⟩
```

The server passes `serve` a `Pager`, which signs and reads the cursors. A table with such a row
and no pager answers `500`.

`Link.toString_plain` shows that the URL can't end the `<` and `>` part of the header early.
-/

@[expose] public section

namespace Espal

universe u

/-- One page of a list. -/
structure Page (α : Type) where
  /-- The items on this page, in order. -/
  items : List α
  /-- The link to the next page, sent in the `Link` header. `none` marks the last page. -/
  next : Option Link

/-- The value of a `Link` header that names `next` as the next page. -/
def Page.nextHeader (next : Link) : String :=
  "<" ++ toString next ++ ">; rel=\"next\""

/-- A page answers as its items do, with a `Link` header when a next page exists. -/
instance {α : Type} [ToReply (List α)] : ToReply (Page α) :=
  ⟨fun page =>
    let reply := toReply page.items
    match page.next with
    | some next => { reply with headers := ("link", Page.nextHeader next) :: reply.headers }
    | none => reply⟩

/-- A page with a next page adds one `Link` header to the reply of its items. -/
theorem Page.toReply_link {α : Type} [ToReply (List α)] (items : List α) (next : Link) :
    (toReply (Page.mk items (some next))).headers =
      ("link", "<" ++ toString next ++ ">; rel=\"next\"") :: (toReply items).headers :=
  rfl

/-- The last page answers exactly as its items do. -/
theorem Page.toReply_last {α : Type} [ToReply (List α)] (items : List α) :
    toReply (Page.mk items none) = toReply items :=
  rfl

/-! ## Pages that a cursor continues -/

/-- How a list handler's result becomes its page, or the reply for its error. -/
class ToPaged (ρ : Type u) (α π : outParam Type) where
  /-- The program that gives the page. -/
  run : ρ → Eff (Except Reply (Paged α π))

instance {α π : Type} : ToPaged (Paged α π) α π :=
  ⟨fun paged => pure (.ok paged)⟩

instance {α π : Type} : ToPaged (Eff (Paged α π)) α π :=
  ⟨fun program => .ok <$> program⟩

instance {ε α π : Type} [ToReply ε] : ToPaged (ExceptT ε Eff (Paged α π)) α π :=
  ⟨fun program => do
    match ← program.run with
    | .ok paged =>
      pure (.ok paged)
    | .error error =>
      pure (.error (toReply error))⟩

/-- Answers a request for a page of a list. It reads the request's cursor with `pager`, runs
`handler` from that position, and answers with the items and a `Link` header for the next page.
A refused cursor gets `400`, and the log says why. A server with no pager answers `500`, since it
can't sign the next cursor. A cursor stays good for `pager.lifetime` seconds from the clock's
time. -/
def Paging.answer {α π : Type} [Position π] [ToReply (List α)] (pager : Option Pager)
    (tenant : Option Tenant) (path : List String) (query : Query)
    (handler : After π → Eff (Except Reply (Paged α π))) : Eff Reply := do
  match pager with
  | none =>
    log "paging: the server has no pager, so it can't sign a cursor"
    pure Reply.internalError
  | some pager =>
    let seconds := (← now) / 1000
    let scope := Paging.scope tenant path query
    match Paging.after? pager scope seconds query with
    | .error refusal =>
      log s!"paging: cursor refused, {repr refusal}"
      pure Reply.badCursor
    | .ok after =>
      match ← handler after with
      | .error reply =>
        pure reply
      | .ok paged =>
        let expires := UInt64.ofNat (seconds + pager.lifetime)
        pure
            (toReply
              (Page.mk paged.items (paged.next.map (Paging.next pager scope expires path query))))

end Espal
