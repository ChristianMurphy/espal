# lean-json for JSON

Espal reads and writes JSON with [lean-json](https://github.com/paulbutcher/lean-json), and adds a round-trip class whose instances a deriving handler proves. This note records the decision for the JSON part of the [packages, endpoints and the JSON API](../../ROADMAP.md#packages-endpoints-and-the-json-api) milestone, made in October 2026. It first covered lean-json at commit `4a0cf59`. Espal now builds on lean-json 0.5.0 with Lean 4.36.0, and the classes below follow that release.

## What Espal takes

- The `Json` value type. Objects keep their order, and a number is an `Int` mantissa with an `Int` exponent.
- `parse`, `parseBytes` and `compress`, with lean-json's strict defaults. The parser refuses repeated keys and lone surrogates, nesting deeper than 1,024 levels, and numbers longer than 1,000 digits.
- The `ToJson` and `FromJson` classes, and their instances for common types.

## Why

- It imports only `Std`. A program that parses and prints JSON with it is 3.3 MB stripped, while `Lean.Data.Json` made the spike's server 120 MB.
- Paul Butcher proves its parser sound and complete against the grammar of RFC 8259. `parse_compress` proves that parsing printed JSON gives the same value back. These proofs use only `propext`, `Classical.choice` and `Quot.sound`.
- It has no `sorry`, `partial`, `unsafe`, `implemented_by` or `extern`. Its traversals keep pending work on the heap, so deep nesting gives an error, not a crash.
- It built with no warnings on Lean 4.35.0, and its tests passed.
- Building the same parts ourselves would go against the [contributing guide](../../CONTRIBUTING.md), which prefers an existing library under a compatible license.

## What Espal adds

- The classes and the theorem below. `deriving Json` writes the instances for a structure or an inductive type and proves them. A parameter that a field's type mentions takes codec instances, and `NotNullJson` only when a field needs it. A phantom parameter, as in `Key α`, takes none. A field can also hold the type itself, or an `Array`, `List` or `Option` of it. That decoder counts down from the depth of its input, so it needs no `partial`, and its proof is by induction on the count.
- A structure travels as an object with one key per data field. An inductive type whose constructors take no arguments travels as a string, such as `"red"`. Any other inductive type travels as an object whose `kind` key names the constructor, such as `{"kind": "circle", "radius": 2}`. That is the shape of a TypeScript discriminated union and of an OpenAPI `discriminator`.
- Espal uses lean-json's `LawfulJson`, whose round trip holds for the values that satisfy the type's `Valid` predicate. `espal-json` adds `TotalJson`, which says every value is valid, and `NotNullJson`. Both have instances for `Bool`, `String`, `Unit`, `Json`, `Number`, `Array`, `List`, pairs and `Option`.
- Decoders return lean-json's `DecodeError`, which lists each failure with the path to it. Problem details print that path as a JSON Pointer. lean-json keeps at most 100 failures.
- Espal keeps its own deriving handler. lean-json's handler writes a union as `{"circle": {"radius": 2}}`, takes no proof fields, and rejects unknown keys only on request.
- `decodeBody` parses and decodes a request body. A body that isn't JSON gives a `400` problem, and one that fails its types or checks gives a `422` that lists the failures. `Problem` encodes to RFC 9457's `application/problem+json`, with each pointer as a URI fragment such as `#/items/1/price`.
- Integers of 64 bits or more, such as `Nat`, `Int`, `UInt64` and `Int64`, travel as decimal strings, as [client and server agreement](../../ROADMAP.md#client-and-server-agree) says. Smaller integers travel as numbers. lean-json prints `Nat` and `Int` as numbers. Its decoder refuses a number with more than 1,000 trailing zeros, so neither type round trips for every value. lean-json's `LawfulJson` instances for them hold only for values under that bound. Espal gives them no `TotalJson` instance, so a derived codec rejects a `Nat` field. `Int32` and `Small`, a natural number below 2^53, travel as numbers. `Int64` and `UInt64` travel as decimal strings, such as `"-42"`. Espal's `Int64` decoder accepts only the spelling its encoder writes, so `"007"`, `"-0"` and `"+5"` fail. `UInt64` keeps lean-json's decoder, which also accepts leading zeros. A type for unbounded integers comes later.
- Streaming decoders with the [chunk-split proof](../../ROADMAP.md#streaming-decoders-agree-with-whole-body-decoders).

## The round-trip statements

```lean
/-- lean-json's class. `fromJson?` reads back what `toJson` writes for each valid value. -/
class LawfulJson (α : Type u) [ToJson α] [FromJson α] where
  Valid : α → Prop := fun _ => True
  fromJson?_toJson : ∀ x, Valid x → fromJson? (toJson x) = .ok x

/-- Every value is valid, so the round trip has no condition. -/
class TotalJson (α : Type u) [ToJson α] [FromJson α] [LawfulJson α] : Prop where
  valid (x : α) : LawfulJson.Valid x

theorem Espal.fromJson?_toJson [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α] (x : α) :
    fromJson? (toJson x) = .ok x

/-- `toJson` never writes `null`, so `Option α` can use `null` for `none`. -/
class NotNullJson (α : Type u) [ToJson α] : Prop where
  toJson_ne_null (x : α) : toJson x ≠ .null

instance [ToJson α] [FromJson α] [LawfulJson α] [TotalJson α] [NotNullJson α] :
    TotalJson (Option α)

/-- Every number in `j` is exactly a finite IEEE 754 double. -/
def DoubleNumbers (j : Json) : Prop :=
  ∀ n ∈ j.numbers, ∃ f : Float, Number.ofFloat? f = some n

/-- What `toJson` writes prints as text that the parser, and a JavaScript reader, read back
unchanged. -/
class WireJson (α : Type u) [ToJson α] : Prop where
  canonicalNumbers (x : α) : (toJson x).CanonicalNumbers
  uniqueKeys (x : α) : (toJson x).UniqueKeys
  doubleNumbers (x : α) : DoubleNumbers (toJson x)

/-- The full trip through text, with the parser's default settings. -/
theorem fromJson?_parse_compress [ToJson α] [FromJson α] [LawfulJson α] [WireJson α]
    (x : α) (hdepth : (toJson x).depth ≤ 1024) :
    ((parse (compress (toJson x))).toOption.bind
      fun j => (fromJson? j : Except String α).toOption) = some x
```

- `LawfulJson` covers the trip from a value to a tree and back. `deriving Json` proves it with `Valid` left at its default, and then proves `TotalJson`.
- The `WireJson` class and the text theorem below are Espal's earlier design. lean-json 0.5.0 has its own `WireJson` and `fromJson?_parse_compress`, and Espal has yet to move to them.
- `Option α` writes `none` as `null`, so `none` and `some none` share an encoding in `Option (Option α)`. `NotNullJson α` rules that out, and the `Option` instance needs it.
- `WireJson` adds what printing and parsing need. A number has one spelling, and no object repeats a key.
- `DoubleNumbers` covers JavaScript readers. `JSON.parse` rounds each number to the nearest double, so a number that is already a double reads back unchanged. Lean can't prove a claim about JavaScript, so a Node test checks the values Espal prints.
- Depth appears once, as the theorem's hypothesis, since no class can bound the depth of every value of a recursive type.
- The theorem covers the default settings, which keep the 1,000-digit limit. `parse_compress` holds only with that limit off. The longest exact decimal of a double has 767 digits, so `DoubleNumbers` keeps every number within the limit. The proof needs one more lemma in lean-json, which covers parsing under a digit limit.

## Changes offered upstream

Espal offers lean-json these changes before building them here.

- [lean-json#5](https://github.com/paulbutcher/lean-json/issues/5) asks for a lemma that gives the round trip under the parser's default digit limit. lean-json 0.5.0 has `parse_compress_of_fits`.
- [lean-json#6](https://github.com/paulbutcher/lean-json/issues/6) proposes `LawfulJson` and `WireJson`, with a deriving handler that proves them. lean-json 0.5.0 has both classes. The question of where the finite-double rule belongs is still open.
- [lean-json#7](https://github.com/paulbutcher/lean-json/issues/7) asks for decode errors that carry a path, and for an option to reject unknown keys. lean-json 0.5.0 has `DecodeError` and `@[json_deny_unknown_fields]`.

## If lean-json stalls

Espal copies the library with its Apache 2.0 notice, as the contributing guide allows, and keeps it current by hand. That happens if lean-json stops following Lean releases or turns down a change Espal needs.

## Risks

- One person maintains lean-json, and its first release came in October 2026.
- `parseBytes` checks UTF-8 and then parses a `String`, which costs a copy of each request body. A parser that reads bytes directly would avoid it.
- Espal's instances for large integers must not clash with lean-json's instances for the same types.
