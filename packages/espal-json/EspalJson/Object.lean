/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalJson.Lawful

/-!
# Objects with named fields

A derived codec writes a structure as an object with one key per field, and reads it back with
the functions here. The lemmas let the derived round-trip proof run as one `simp` call. Each
lookup reduces through the pushes that built the object, and no proof splits on whether an
optional field is present.

A field named with a trailing `?` is optional. The encoder leaves it out when it is `none`, and
the decoder reads both a missing key and `null` as `none`. The key drops the `?`.

A constructor with fields becomes a tagged object, whose `kind` key names the constructor, as in
`{"kind": "circle", "radius": 2}`. Its other keys follow the rules for structure fields.
-/

@[expose] public section

universe u v

namespace Espal

open Json

/-- Appends the field `(key, toJson v)`. -/
def pushField {α : Type u} [ToJson α] (fields : Array (String × Json)) (key : String) (v : α) :
    Array (String × Json) :=
  fields.push (key, toJson v)

/-- Appends the field `(key, toJson v)` if the value is `some v`. -/
def pushOpt {α : Type u} [ToJson α] (fields : Array (String × Json)) (key : String) :
    Option α → Array (String × Json)
  | none => fields
  | some v => fields.push (key, toJson v)

/-- Appends the field `"kind": tag`, which names the constructor of a tagged object. -/
def pushTag (fields : Array (String × Json)) (tag : String) : Array (String × Json) :=
  fields.push ("kind", .str tag)

/-- A required field's value from its lookup, or "missing". Failures sit under the key. -/
def required {α : Type u} [FromJson α] (key : String) : Option Json → Except DecodeError α
  | some j => DecodeError.at? (.field key) (fromJson? j)
  | none => .error (DecodeError.missing.under (.field key))

/-- An optional field's value from its lookup. A missing key and `null` both give `none`. -/
def optional {α : Type u} [FromJson α] (key : String) : Option Json → Except DecodeError (Option α)
  | some j => DecodeError.at? (.field key) (fromJson? j)
  | none => .ok none

/-- The field named `key`, or "missing" if the object has none. -/
def field {α : Type u} [FromJson α] (fields : Array (String × Json)) (key : String) :
    Except DecodeError α :=
  required key (findLast? fields key)

/-- The optional field named `key`. -/
def optField {α : Type u} [FromJson α] (fields : Array (String × Json)) (key : String) :
    Except DecodeError (Option α) :=
  optional key (findLast? fields key)

/-- The constructor name that a tagged object's `kind` key holds. -/
def tagOf (fields : Array (String × Json)) : Except DecodeError String :=
  match findLast? fields "kind" with
  | some (.str tag) => .ok tag
  | some _ => .error ((DecodeError.wrongType "a string").under (.field "kind"))
  | none => .error (DecodeError.missing.under (.field "kind"))

/-- The failures of both, in order. -/
def also : Option DecodeError → Option DecodeError → Option DecodeError
  | none, b => b
  | some a, none => some a
  | some a, some b => some (a ++ b)

/-- A failure for each key not in `known`, in the order the object lists them. -/
def unknownKeys (fields : Array (String × Json)) (known : List String) : Option DecodeError :=
  fields.foldl (init := none) fun acc (k, _) =>
    if known.contains k then acc else also acc (some (DecodeError.unexpected.under (.field k)))

/-- A failure if the decoded fields fail a check, saying which. -/
def check (detail : String) (p : Prop) [Decidable p] : Option DecodeError :=
  if p then none else some (.custom detail)

/-- The failure of a check, followed by the failures in `rest`. -/
def checkFailed (detail : String) : Option DecodeError → DecodeError
  | none => .custom detail
  | some e => .custom detail ++ e

/-- The failures of the fields, followed by those in `extra`. -/
def failed (failures : DecodeError) : Option DecodeError → DecodeError
  | none => failures
  | some e => failures ++ e

/-- The value, unless an earlier step found unknown keys. -/
def finish {α : Type u} (extra : Option DecodeError) (x : α) : Except DecodeError α :=
  match extra with
  | none => .ok x
  | some e => .error e

/-! ## Lemmas for the derived proofs -/

@[simp]
theorem both_ok {α : Type u} {β : Type v} (a : α) (b : β) :
    DecodeError.both (.ok a) (.ok b) = .ok (a, b) :=
  rfl

@[simp]
theorem at?_ok {α : Type u} (s : Step) (x : α) : DecodeError.at? s (.ok x) = .ok x :=
  rfl

@[simp]
theorem findLast?_empty {α : Type u} (k : String) : findLast? (#[] : Array (String × α)) k = none :=
  rfl

@[simp]
theorem findLast?_pushField {α : Type u} [ToJson α] (fields : Array (String × Json)) (key : String)
    (v : α) (k : String) :
    findLast? (pushField fields key v) k =
      if key == k then some (toJson v) else findLast? fields k :=
  findLast?_push fields key (toJson v) k

@[simp]
theorem findLast?_pushTag (fields : Array (String × Json)) (tag : String) (k : String) :
    findLast? (pushTag fields tag) k =
      if "kind" == k then some (.str tag) else findLast? fields k :=
  findLast?_push fields "kind" (.str tag) k

@[simp]
theorem findLast?_pushOpt {α : Type u} [ToJson α] (fields : Array (String × Json)) (key : String)
    (o : Option α) (k : String) :
    findLast? (pushOpt fields key o) k =
      if key == k then (o.map toJson).or (findLast? fields k) else findLast? fields k := by
  cases o <;> split <;> simp_all [pushOpt, findLast?_push]

@[simp]
theorem required_some_toJson {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α]
    (key : String) (x : α) : required key (some (toJson x)) = .ok x := by
  simp [required, fromJson?_toJson]

@[simp]
theorem optional_map_toJson {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α]
    [NotNullJson α] (key : String) (o : Option α) : optional key (o.map toJson) = .ok o := by
  cases o with
  | none => rfl
  | some x =>
    have := fromJson?_toJson (some x)
    simp only [optional, Option.map_some]
    rw [show toJson x = toJson (some x) from rfl, this]
    rfl

@[simp]
theorem unknownKeys_empty (known : List String) : unknownKeys #[] known = none :=
  rfl

@[simp]
theorem unknownKeys_push (fields : Array (String × Json)) (known : List String) (k : String)
    (j : Json) (h : k ∈ known) :
    unknownKeys (fields.push (k, j)) known = unknownKeys fields known := by simp [unknownKeys, h]

@[simp]
theorem unknownKeys_pushField {α : Type u} [ToJson α] (fields : Array (String × Json))
    (known : List String) (k : String) (v : α) (h : k ∈ known) :
    unknownKeys (pushField fields k v) known = unknownKeys fields known :=
  unknownKeys_push fields known k (toJson v) h

@[simp]
theorem unknownKeys_pushTag (fields : Array (String × Json)) (known : List String) (tag : String)
    (h : "kind" ∈ known) : unknownKeys (pushTag fields tag) known = unknownKeys fields known :=
  unknownKeys_push fields known "kind" (.str tag) h

@[simp]
theorem unknownKeys_pushOpt {α : Type u} [ToJson α] (fields : Array (String × Json))
    (known : List String) (k : String) (o : Option α) (h : k ∈ known) :
    unknownKeys (pushOpt fields k o) known = unknownKeys fields known := by
  cases o <;> simp [pushOpt, h]

@[simp]
theorem finish_none {α : Type u} (x : α) : finish none x = .ok x :=
  rfl

end Espal
