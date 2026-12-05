module

public import EspalJson
meta import EspalJson
import EspalTests.JsonDeriveParams
meta import EspalTests.JsonDeriveParams
import EspalTests.JsonDeriveRecursive
meta import EspalTests.JsonDeriveRecursive
public import Json
meta import Json

/-!
Tests for `TotalWire` and the trip through text. `deriving Json` proves `WireJson` and `TotalWire`
for structures, inductive types, recursive types and types with parameters. `Json` and `Number`
have no `TotalWire` instance, and the examples here show the values that rule one out.
-/

open Json Espal

namespace WireTests

open DeriveRecursive DeriveParams

/-- Whether `x` printed, parsed and decoded prints the same again. -/
def trips {α : Type} [ToJson α] [FromJson α] (x : α) : Bool :=
  match parse (compress (toJson x)) with
  | .ok j =>
    match (fromJson? j : Except DecodeError α) with
    | .ok y => compress (toJson y) == compress (toJson x)
    | .error _ => false
  | .error _ => false

/-! Derived types are `TotalWire`, and the theorem applies to them. -/

example : TotalWire Tree :=
  inferInstance

example : TotalWire Comment :=
  inferInstance

example : TotalWire (Page (Key Opaque)) :=
  inferInstance

example : TotalWire (Result String (Page Int32)) :=
  inferInstance

example : TotalWire (Array (Option Int64) × List Small) :=
  inferInstance

example (t : Tree) (hdig : Spec.NumbersFit 1000 (compress (toJson t)).toList)
    (hdepth : depth (toJson t) ≤ 1024) :
    ∃ j, parse (compress (toJson t)) = .ok j ∧ fromJson? j = .ok t :=
  Espal.fromJson?_parse_compress t hdig hdepth

#guard
  trips
    (Tree.node "ab" #[.leaf 1, .wrap (.leaf (-2))] (some (.leaf 3)) none [.leaf 2147483647]
      (by decide))

#guard trips ({ items := #[(-9223372036854775808 : Int64), 7], next? := some "p2" } : Page Int64)

/-! A `Json` value can repeat a key, and the parser refuses the text it prints. A `Number` can
have a second spelling, and the parser reads the canonical one back. -/

#guard !uniqueKeys (.obj #[("a", .null), ("a", .null)])

#guard (parse (compress (.obj #[("a", .null), ("a", .null)]))).toOption.isNone

#guard !canonicalNumbers (.num ⟨10, 0⟩)

#guard (parse (compress (.num ⟨10, 0⟩))).toOption == some (.num ⟨1, 1⟩)

/--
error: failed to synthesize instance of type class
  TotalWire Json

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : TotalWire Json :=
  inferInstance

/--
error: failed to synthesize instance of type class
  TotalWire Number

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : TotalWire Number :=
  inferInstance

/--
error: cannot derive Json for Raw: the field body has type Json, which has no TotalWire instance
-/
#guard_msgs in
structure Raw where
  body : Json
  deriving Json

/-! The derived proofs use only the standard axioms. -/

/-- info: 'DeriveRecursive.instWireJsonTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms instWireJsonTree

/-- info: @instTotalWireKey : ∀ {α : Type}, TotalWire (Key α) -/
#guard_msgs in
#check @instTotalWireKey

end WireTests
