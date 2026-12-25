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

`Link.toString_plain` shows that the URL can't end the `<` and `>` part of the header early.
-/

@[expose] public section

namespace Espal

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

end Espal
