/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import Json.Lawful

/-!
# Codecs that round trip for every value

lean-json's `LawfulJson α` says that decoding what `toJson` writes gives the value back, for each
value its `Valid` admits. `TotalJson α` says `Valid` admits every value of `α`, so
`Espal.fromJson?_toJson` holds with no premise. It covers the trip from a value to a `Json` tree
and back. Printing and parsing are a separate step, which lean-json's `WireJson` covers.

`Nat` and `Int` have no `TotalJson` instance. lean-json's decoder refuses a number that ends in
more than a thousand zeros, so their round trip holds only below that bound.

`Option α` writes `none` as `null`, so `none` and `some none` share an encoding in
`Option (Option α)`. Its instance therefore needs `NotNullJson α`, which says no value of `α`
encodes as `null`.
-/

@[expose] public section

universe u v

namespace Espal

open Json

/-- Every value of `α` meets lean-json's condition for a round trip. -/
class TotalJson (α : Type u) [ToJson α] [FromJson α] [LawfulJson α] : Prop where
  /-- `LawfulJson.Valid` admits every value. -/
  valid (x : α) : LawfulJson.Valid x

/-- `toJson` never writes `null`, so `Option α` can use `null` for `none`. -/
class NotNullJson (α : Type u) [ToJson α] : Prop where
  /-- No value encodes as `null`. -/
  toJson_ne_null (x : α) : toJson x ≠ .null

export NotNullJson (toJson_ne_null)

/-- `fromJson?` reads back what `toJson` writes, for every value. -/
theorem fromJson?_toJson {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α] (x : α) :
    fromJson? (toJson x) = .ok x :=
  LawfulJson.fromJson?_toJson x (TotalJson.valid x)

instance : TotalJson Json :=
  ⟨fun _ => trivial⟩

instance : TotalJson Number :=
  ⟨fun _ => trivial⟩

instance : NotNullJson Number :=
  ⟨fun _ => nofun⟩

instance : TotalJson Bool :=
  ⟨fun _ => trivial⟩

instance : NotNullJson Bool :=
  ⟨fun _ => nofun⟩

instance : TotalJson String :=
  ⟨fun _ => trivial⟩

instance : NotNullJson String :=
  ⟨fun _ => nofun⟩

instance : TotalJson Unit :=
  ⟨fun _ => trivial⟩

instance : NotNullJson Unit :=
  ⟨fun _ => nofun⟩

instance {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α] : TotalJson (Array α) :=
  ⟨fun _ x _ => TotalJson.valid x⟩

instance {α : Type u} [ToJson α] : NotNullJson (Array α) :=
  ⟨fun _ => nofun⟩

instance {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α] : TotalJson (List α) :=
  ⟨fun _ x _ => TotalJson.valid x⟩

instance {α : Type u} [ToJson α] : NotNullJson (List α) :=
  ⟨fun _ => nofun⟩

instance {α : Type u} {β : Type v} [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α] [ToJson β]
    [FromJson β] [LawfulJson β] [TotalJson β] : TotalJson (α × β) :=
  ⟨fun p => ⟨TotalJson.valid p.1, TotalJson.valid p.2⟩⟩

instance {α : Type u} {β : Type v} [ToJson α] [ToJson β] : NotNullJson (α × β) :=
  ⟨fun _ => nofun⟩

instance {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α] [NotNullJson α] :
    TotalJson (Option α)
    where
  valid
    | none => trivial
    | some a => ⟨TotalJson.valid a, toJson_ne_null a⟩

end Espal
