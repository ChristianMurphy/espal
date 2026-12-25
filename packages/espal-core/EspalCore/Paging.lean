/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Query
public import EspalCore.Tenant

/-!
# Paging with cursors

A list handler takes an `After`, which holds the position where its page starts, and returns a
`Paged`, which holds the items and the position where the next page starts. The handler never
sees a cursor. A `Pager` signs each next position into a cursor and reads a request's cursor back.

`Paging.scope` builds the `Cursor.Scope` of a request from its tenant, its path and its query. It
leaves out `cursor` and `limit`, so a client can change the page size between pages. Every other
query value ties the cursor, whether or not the handler reads it.

`Paging.after?` reads the position from a request, and `Paging.next` writes the link to the next
page. `Paging.after?_next` shows that the request for a next link reads back the position the
link was built from. `Paging.verified_of_after?` shows that a position reaches a handler only
through one cursor that the pager accepted for the request's own scope.
-/

@[expose] public section

namespace Espal

namespace Cursor

/-- What a cursor is tied to. A cursor made for one scope is refused for any other. -/
structure Scope where
  /-- Whose rows the list holds, or `none` for a list outside every tenant. -/
  tenant : Option Tenant
  /-- The decoded path segments of the list's route, with its captures filled. -/
  collection : List String
  /-- The names and values of the filters and the sort order, in the order the request sent
  them. -/
  filters : List (String × String)
  deriving DecidableEq, Repr

/-- Why a cursor was refused. -/
inductive Refusal where
  /-- The text isn't a cursor, the request sent more than one, or its position doesn't read. -/
  | malformed
  /-- No key gives the MAC for this scope. -/
  | forged
  /-- The time is at or after the cursor's expiry. -/
  | expired
  deriving Repr, DecidableEq

end Cursor

/-! ## Positions -/

/-- A type that says where a page starts, such as the sort key of the last row. -/
class Position (π : Type) where
  /-- The position as bytes, which a cursor holds. -/
  write : π → ByteArray
  /-- The position that bytes spell, if they spell one. -/
  read? : ByteArray → Option π
  /-- Reading a written position gives it back. -/
  read?_write : ∀ position, read? (write position) = some position

theorem Position.fromUTF8?_toUTF8 (text : String) : String.fromUTF8? text.toUTF8 = some text := by
  simp [String.fromUTF8?, text.isValidUTF8]

instance : Position String where
  write text := text.toUTF8
  read? bytes := String.fromUTF8? bytes
  read?_write := Position.fromUTF8?_toUTF8

instance : Position Nat where
  write n := (toString n).toUTF8
  read? bytes := (String.fromUTF8? bytes).bind natOfDigits?
  read?_write n := by simp only [Position.fromUTF8?_toUTF8, Option.bind_some, natOfDigits?_toString]

instance : Position Int32 where
  write i := Position.write i.toUInt32.toNat
  read? bytes := (Position.read? (π := Nat) bytes).map fun n => (UInt32.ofNat n).toInt32
  read?_write i := by
    simp only [Position.read?_write, Option.map_some, UInt32.ofNat_toNat, Int32.toInt32_toUInt32]

/-- The first of a pair after its length in ones and a `0`, then the second. -/
def Position.pairBytes (first second : List UInt8) : List UInt8 :=
  List.replicate first.length 1 ++ 0 :: (first ++ second)

/-- The two parts that `pairBytes` joined. -/
def Position.pairParts (bytes : List UInt8) : List UInt8 × List UInt8 :=
  let length := (bytes.takeWhile (· == 1)).length
  let rest := bytes.drop (length + 1)
  (rest.take length, rest.drop length)

theorem Position.pairParts_pairBytes (first second : List UInt8) :
    Position.pairParts (Position.pairBytes first second) = (first, second) := by
  have ones :
    (List.replicate first.length (1 : UInt8) ++ 0 :: (first ++ second)).takeWhile (· == 1) =
      List.replicate first.length 1 := by
    rw [List.takeWhile_append_of_pos (by simp)]
    simp
  have dropped :
    (List.replicate first.length (1 : UInt8) ++ 0 :: (first ++ second)).drop (first.length + 1) =
      first ++ second := by
    rw [show
        List.replicate first.length (1 : UInt8) ++ 0 :: (first ++ second) =
          (List.replicate first.length 1 ++ [0]) ++ (first ++ second)
        from by simp]
    exact List.drop_left' (by simp)
  simp [Position.pairParts, Position.pairBytes, ones, dropped]

instance {π ρ : Type} [Position π] [Position ρ] : Position (π × ρ) where
  write pair :=
    ⟨(Position.pairBytes (Position.write pair.1).data.toList
          (Position.write pair.2).data.toList).toArray⟩
  read? bytes := do
    let parts := Position.pairParts bytes.data.toList
    let first ← Position.read? ⟨parts.1.toArray⟩
    let second ← Position.read? ⟨parts.2.toArray⟩
    pure (first, second)
  read?_write pair := by
    have whole : ∀ bytes : ByteArray, (⟨bytes.data.toList.toArray⟩ : ByteArray) = bytes := fun _ =>
      rfl
    simp only [Position.pairParts_pairBytes, whole, Position.read?_write, bind, Option.bind]
    rfl

/-! ## What a handler takes and returns -/

/-- Where a list handler's page starts. `none` is the first page, and any other position comes
from a cursor that the server's `Pager` accepted. Only this module can build one. -/
structure After (π : Type) where private mk ::
  /-- The position, or `none` for the first page. -/
  position? : Option π

/-- A page of items and the position where the next page starts. -/
structure Paged (α π : Type) where
  /-- The items on this page, in order. -/
  items : List α
  /-- Where the next page starts. `none` marks the last page. -/
  next : Option π

/-! ## Pagers -/

/-- How a server writes and reads cursors. -/
structure Pager where
  /-- The cursor for a position in a scope, good until the second `expires`. -/
  sign : Cursor.Scope → UInt64 → ByteArray → String
  /-- The position that a cursor holds, when it was signed for this scope and the time in
  seconds is before its expiry. -/
  verify : Cursor.Scope → Nat → String → Except Cursor.Refusal ByteArray
  /-- How many seconds a cursor stays good, which is a day unless the app says otherwise. -/
  lifetime : Nat := 86400

/-- A pager reads back each cursor it writes, for the same scope and before the expiry. -/
def Pager.Lawful (pager : Pager) : Prop :=
  ∀ scope expires position seconds,
    seconds < expires.toNat →
      pager.verify scope seconds (pager.sign scope expires position) = .ok position

namespace Paging

/-- The scope of a request for a list. It holds every query value but `cursor` and `limit`. -/
def scope (tenant : Option Tenant) (path : List String) (query : Query) : Cursor.Scope :=
  ⟨tenant, path, query.filter fun pair => pair.1 != "cursor" && pair.1 != "limit"⟩

/-- Where the page that a request asks for starts. A request with no `cursor` asks for the first
page. One `cursor` gives the position it holds, if `pager` accepts it for `scope` at `seconds`.
More than one is refused. -/
@[no_expose]
def after? {π : Type} [Position π] (pager : Pager) (scope : Cursor.Scope) (seconds : Nat)
    (query : Query) : Except Cursor.Refusal (After π) :=
  match (query.filter (·.1 == "cursor")).map (·.2) with
  | [] => .ok ⟨none⟩
  | [text] =>
    match pager.verify scope seconds text with
    | .ok bytes =>
      match Position.read? bytes with
      | some position => .ok ⟨some position⟩
      | none => .error .malformed
    | .error refusal => .error refusal
  | _ :: _ :: _ => .error .malformed

/-- The link to the page that starts at `position`. It is the request's own path and query, with
its `cursor` replaced by one signed for `scope`. -/
def next {π : Type} [Position π] (pager : Pager) (scope : Cursor.Scope) (expires : UInt64)
    (path : List String) (query : Query) (position : π) : Link :=
  ⟨path,
    query.filter (·.1 != "cursor") ++
      [("cursor", pager.sign scope expires (Position.write position))]⟩

/-- A next link has the scope of the request it was built from. -/
theorem scope_next {π : Type} [Position π] (pager : Pager) (tenant : Option Tenant)
    (path : List String) (query : Query) (expires : UInt64) (position : π) :
    scope tenant path (next pager (scope tenant path query) expires path query position).query =
      scope tenant path query := by
  simp only [scope, next, List.filter_append, List.filter_filter, Cursor.Scope.mk.injEq, true_and]
  have none :
    ∀ text : String,
      List.filter (fun pair : String × String => pair.1 != "cursor" && pair.1 != "limit")
          [("cursor", text)] =
        [] :=
    fun _ => by simp
  rw [none, List.append_nil]
  congr 1
  funext pair
  by_cases cursor : pair.1 = "cursor" <;> simp [cursor]

/-- The request for a next link, before the link expires, asks for the position the link was
built from. -/
theorem after?_next {π : Type} [Position π] (pager : Pager) (lawful : pager.Lawful)
    (tenant : Option Tenant) (path : List String) (query : Query) (expires : UInt64) (seconds : Nat)
    (position : π) (live : seconds < expires.toNat) :
    ∃ after,
      after? pager (scope tenant path query) seconds
            (next pager (scope tenant path query) expires path query position).query =
          .ok after ∧
        after.position? = some position := by
  have cursors :
    ((next pager (scope tenant path query) expires path query position).query.filter
            (·.1 == "cursor")).map
        (·.2) =
      [pager.sign (scope tenant path query) expires (Position.write position)] := by
    simp [next, List.filter_append, List.filter_filter]
  exact
    ⟨⟨some position⟩, by simp only [after?, cursors, lawful _ _ _ _ live, Position.read?_write],
      rfl⟩

/-- A position reaches a handler only through one cursor that the pager accepted for the scope,
and whose bytes read as that position. -/
theorem verified_of_after? {π : Type} [Position π] (pager : Pager) (scope : Cursor.Scope)
    (seconds : Nat) (query : Query) (position : π) (after : After π)
    (accepted : after? pager scope seconds query = .ok after)
    (held : after.position? = some position) :
    ∃ text bytes,
      (query.filter (·.1 == "cursor")).map (·.2) = [text] ∧
        pager.verify scope seconds text = .ok bytes ∧ Position.read? bytes = some position := by
  unfold after? at accepted
  split at accepted
  · simp only [Except.ok.injEq] at accepted
    subst accepted
    simp at held
  · rename_i text cursors
    split at accepted
    · rename_i bytes verified
      split at accepted
      · rename_i read found
        simp only [Except.ok.injEq] at accepted
        subst accepted
        simp only [Option.some.injEq] at held
        exact ⟨text, bytes, cursors, verified, held ▸ found⟩
      · simp at accepted
    · simp at accepted
  · simp at accepted

end Paging

end Espal
