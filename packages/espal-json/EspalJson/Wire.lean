/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalJson.Int32
public import EspalJson.Int64
public import EspalJson.Recursive
public import EspalJson.Small
public import EspalJson.UInt64
public import Json.RoundTrip

/-!
# Codecs whose output survives printing and parsing

lean-json's `WireJson α` says that what `toJson` writes prints as text the parser reads back
unchanged, for each value its `Valid` admits. `TotalWire α` says `Valid` admits every value of
`α`. With `TotalJson`, that gives `Espal.fromJson?_parse_compress`, the trip from a value to text
and back under the parser's default settings.

`Json` and `Number` have no `TotalWire` instance. A `Json` value can repeat a key, and a `Number`
can have a second spelling, and the parser reads neither back unchanged.

The lemmas after the theorem serve the proofs that `deriving Json` writes.
-/

@[expose] public section

universe u v

namespace Espal

open Json

/-- Every value of `α` meets lean-json's condition for printing and parsing. -/
class TotalWire (α : Type u) [ToJson α] [WireJson α] : Prop where
  /-- `WireJson.Valid` admits every value. -/
  valid (x : α) : WireJson.Valid x

/--
The trip through text under the parser's default settings. `hdig` says each printed number has
at most 1,000 digits, and `hdepth` says the value nests at most 1,024 levels deep.
-/
theorem fromJson?_parse_compress {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α]
    [WireJson α] [TotalWire α] (x : α) (hdig : Spec.NumbersFit 1000 (compress (toJson x)).toList)
    (hdepth : depth (toJson x) ≤ 1024) :
    ∃ j, parse (compress (toJson x)) = .ok j ∧ fromJson? j = .ok x :=
  Json.fromJson?_parse_compress (TotalJson.valid x) (TotalWire.valid x)
    (fun k hk => by
      cases hk; exact hdig)
    (fun limit hl => by
      cases hl; exact hdepth)

instance : WireJson Int32 where
  canonicalNumbers_toJson x _ := by
    show canonicalNumbers (.num (Number.ofInt x.toInt)) = true
    simpa [canonicalNumbers] using Number.canonical_ofInt x.toInt
  uniqueKeys_toJson _ _ := rfl

instance : WireJson Int64 where
  canonicalNumbers_toJson _ _ := rfl
  uniqueKeys_toJson _ _ := rfl

instance : WireJson Small where
  canonicalNumbers_toJson s _ := by
    show canonicalNumbers (.num (Number.ofNat s.val)) = true
    simp [canonicalNumbers, Number.ofNat, Number.canonical_ofInt]
  uniqueKeys_toJson _ _ := rfl

instance : TotalWire Int32 :=
  ⟨fun _ => trivial⟩

instance : TotalWire Int64 :=
  ⟨fun _ => trivial⟩

instance : TotalWire UInt64 :=
  ⟨fun _ => trivial⟩

instance : TotalWire Small :=
  ⟨fun _ => trivial⟩

instance : TotalWire Bool :=
  ⟨fun _ => trivial⟩

instance : TotalWire String :=
  ⟨fun _ => trivial⟩

instance : TotalWire Unit :=
  ⟨fun _ => trivial⟩

instance {α : Type u} [ToJson α] [WireJson α] [TotalWire α] : TotalWire (Array α) :=
  ⟨fun _ x _ => TotalWire.valid x⟩

instance {α : Type u} [ToJson α] [WireJson α] [TotalWire α] : TotalWire (List α) :=
  ⟨fun _ x _ => TotalWire.valid x⟩

instance {α : Type u} [ToJson α] [WireJson α] [TotalWire α] : TotalWire (Option α) :=
  ⟨fun
    | none => trivial
    | some a => TotalWire.valid a⟩

instance {α : Type u} {β : Type v} [ToJson α] [WireJson α] [TotalWire α] [ToJson β] [WireJson β]
    [TotalWire β] : TotalWire (α × β) :=
  ⟨fun p => ⟨TotalWire.valid p.1, TotalWire.valid p.2⟩⟩

/-! ## Lemmas for the derived proofs -/

/-- The value prints as text that the parser reads back unchanged. -/
def Wire (j : Json) : Prop :=
  CanonicalNumbers j ∧ UniqueKeys j

theorem wire_toJson {α : Type u} [ToJson α] [WireJson α] [TotalWire α] (x : α) : Wire (toJson x) :=
  ⟨WireJson.canonicalNumbers_toJson x (TotalWire.valid x),
    WireJson.uniqueKeys_toJson x (TotalWire.valid x)⟩

/-- The fields' keys come from `keys` in order, and every value is `Wire`. -/
structure FieldsOk (fields : Array (String × Json)) (keys : List String) : Prop where
  /-- The keys in use, in order, are among `keys`. -/
  names : (fields.toList.map Prod.fst).Sublist keys
  /-- Every value is `Wire`. -/
  wire : ∀ p ∈ fields, Wire p.2

theorem FieldsOk.empty : FieldsOk #[] [] :=
  ⟨by simp, by simp⟩

theorem FieldsOk.pushJson {fields : Array (String × Json)} {keys : List String}
    (h : FieldsOk fields keys) (key : String) {j : Json} (hj : Wire j) :
    FieldsOk (pushJson fields key j) (keys ++ [key]) :=
  ⟨by simpa [Espal.pushJson] using List.Sublist.append h.names (List.Sublist.refl [key]), by
    intro p hp
    rcases (mem_pushJson _ _ _ _).mp hp with hp | rfl
    · exact h.wire p hp
    · exact hj⟩

theorem FieldsOk.pushOptJson {fields : Array (String × Json)} {keys : List String}
    (h : FieldsOk fields keys) (key : String) {o : Option Json} (ho : ∀ j, o = some j → Wire j) :
    FieldsOk (pushOptJson fields key o) (keys ++ [key]) := by
  cases o with
  | none => exact ⟨h.names.trans (List.sublist_append_left _ _), h.wire⟩
  | some j => exact h.pushJson key (ho j rfl)

theorem FieldsOk.pushField {α : Type u} [ToJson α] [WireJson α] [TotalWire α]
    {fields : Array (String × Json)} {keys : List String} (h : FieldsOk fields keys) (key : String)
    (v : α) : FieldsOk (pushField fields key v) (keys ++ [key]) :=
  h.pushJson key (wire_toJson v)

theorem FieldsOk.pushOpt {α : Type u} [ToJson α] [WireJson α] [TotalWire α]
    {fields : Array (String × Json)} {keys : List String} (h : FieldsOk fields keys) (key : String)
    (o : Option α) : FieldsOk (pushOpt fields key o) (keys ++ [key]) := by
  cases o with
  | none => exact ⟨h.names.trans (List.sublist_append_left _ _), h.wire⟩
  | some v => exact h.pushJson key (wire_toJson v)

theorem FieldsOk.pushTag {fields : Array (String × Json)} {keys : List String}
    (h : FieldsOk fields keys) (tag : String) : FieldsOk (pushTag fields tag) (keys ++ ["kind"]) :=
  h.pushJson "kind" ⟨rfl, rfl⟩

/-- An object is `Wire` when its fields are and no key repeats. -/
theorem wire_obj {fields : Array (String × Json)} {keys : List String} (h : FieldsOk fields keys)
    (hn : keys.Nodup) : Wire (.obj fields) := by
  have hw : ∀ p ∈ fields.toList, Wire p.2 := fun p hp => h.wire p (by simpa using hp)
  exact
    ⟨canonicalNumbers_mkObj (l := fields.toList) fun p hp => (hw p hp).1,
      uniqueKeys_mkObj (l := fields.toList) (h.names.nodup hn) fun p hp => (hw p hp).2⟩

theorem wire_arr_map {α : Type u} {xs : Array α} {f : α → Json} (h : ∀ x ∈ xs, Wire (f x)) :
    Wire (.arr (xs.map f)) :=
  ⟨Derived.canonicalNumbers_arr_map fun x hx => (h x hx).1,
    Derived.uniqueKeys_arr_map fun x hx => (h x hx).2⟩

theorem wire_arr_list_map {α : Type u} {xs : List α} {f : α → Json} (h : ∀ x ∈ xs, Wire (f x)) :
    Wire (.arr (xs.map f).toArray) := by
  simpa using wire_arr_map (xs := xs.toArray) (f := f) (by simpa using h)

theorem wire_getD_map {α : Type u} {o : Option α} {f : α → Json}
    (h : ∀ x, o = some x → Wire (f x)) : Wire ((o.map f).getD .null) := by
  cases o with
  | none => exact ⟨rfl, rfl⟩
  | some x => exact h x rfl

theorem FieldsOk.pushOptJsonMap {α : Type u} {fields : Array (String × Json)} {keys : List String}
    (h : FieldsOk fields keys) (key : String) {o : Option α} {f : α → Json}
    (ho : ∀ x, o = some x → Wire (f x)) :
    FieldsOk (Espal.pushOptJson fields key (o.map f)) (keys ++ [key]) :=
  h.pushOptJson key fun j hj => by
    cases o with
    | none => cases hj
    | some x =>
      cases hj
      exact ho x rfl

end Espal
