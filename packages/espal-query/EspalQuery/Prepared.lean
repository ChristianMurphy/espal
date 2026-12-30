/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Effect
public import EspalQuery.Wire
public import LeanLinq
public import LeanLinq.Driver.TextCell

/-!
# Prepared queries

A `Prepared` is a lean-linq query compiled to Postgres SQL, with the text fixed and a slot for each
`$1`, `$2` placeholder. `Query.prepare?` builds one from a query alone. It takes no parameter
value, so the text exists before any request does. `prepare% q`, in `EspalQuery.Syntax`, proves
while the program builds that `q` can be prepared.

`Prepared.statement` fills the slots from a `ParamEnv` and gives the `Statement` to send.
`Prepared.statement_sql` shows that two environments give the same SQL text. A request value that
arrives as a named parameter can't reach the text.

A literal value in an expression, such as `18`, also becomes a slot, and its text is fixed with
the SQL. No theorem here says that lean-linq's compiler keeps a literal out of the text. The
compiler writes a limit, an offset and an interval's amount into the text as digits.

`Prepared.statement_sql` holds for any `Prepared`, including one built by hand. The constructor
stays public because `prepare%` has Lean's kernel unfold `Query.prepare?` in the module that uses
it. So the theorem says that `Prepared.statement` puts no value into the text. It doesn't say where
the text came from.

What `prepare?` refuses:

- a query that lean-linq's compiler refuses;
- a query that uses a nullable parameter, since a `Statement` can't carry a SQL `NULL` yet;
- a query that uses a parameter whose name is no plain identifier, or is one of the names
  `p0`, `p1` and so on that lean-linq gives to literals.

Each placeholder carries a cast, as in `$1::int4`, taken from the parameter's declared type.
Postgres then never has to infer a parameter's type.
-/

@[expose] public section

namespace Espal

open LeanLinq

/-- What fills one numbered placeholder. -/
inductive Slot where
  /-- A literal from the query, as the text to send. -/
  | literal (text : String)
  /-- A named parameter, which the request's `ParamEnv` fills. -/
  | named (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Why a query can't be prepared. -/
inductive PrepareError where
  /-- lean-linq's compiler refused the query. -/
  | compile (detail : String)
  /-- The query uses the parameter `name`, which is nullable. -/
  | nullable (name : String)
  /-- The query uses the parameter `name`. That name is no plain identifier, or it is one that
  lean-linq gives to literals. -/
  | name (name : String)
  /-- Two compiled parameters share the placeholder `placeholder`. -/
  | clash (placeholder : String)
  /-- The compiled SQL names `placeholder`, which is no literal and no declared parameter. -/
  | unknown (placeholder : String)
  deriving Repr, BEq, DecidableEq

/-- The Postgres type that a value of `prim` is cast to. -/
def pgType : SqlPrim → String
  | .int => "int4"
  | .long => "int8"
  | .double => "float8"
  | .decimal => "numeric"
  | .string => "text"
  | .bool => "bool"
  | .dateTime => "timestamp"
  | .guid => "uuid"

/-- A literal's text and its Postgres type, or `none` for the null that marks a named parameter. -/
def literal? : SqlValue → Option (String × String)
  | .int i => some (Text.int i, pgType .int)
  | .long i => some (Text.int i, pgType .long)
  | .double f => some (Driver.floatText f, pgType .double)
  | .decimal digits => some (digits, pgType .decimal)
  | .string s => some (s, pgType .string)
  | .bool b => some (if b then "1" else "0", pgType .bool)
  | .dateTime iso => some (iso, pgType .dateTime)
  | .guid g => some (g, pgType .guid)
  | .null => none

/-- Whether `name` is a parameter that `params` declares as never null. The first parameter of
that name decides, since a `ParamEnv` is read the same way. -/
def boundIn (params : List (String × SqlType)) (name : String) : Bool :=
  match params.find? (·.1 == name) with
  | some (_, type) => !type.nullable
  | none => false

/-- Whether every named slot is a parameter that `params` declares as never null. -/
def Slot.allBound (params : List (String × SqlType)) (slots : List Slot) : Bool :=
  slots.all fun
    | .literal _ => true
    | .named name => boundIn params name

/-- Whether `name` is a letter or `_`, followed by letters, digits and `_`, and is none of the
names that lean-linq gives to literals. The placeholder scan relies on that shape. A name that
starts with `:` would read as a cast. -/
def plainName (name : String) : Bool :=
  match name.toList with
  | [] => false
  | first :: rest =>
    (first.isAlpha || first == '_') && rest.all (fun c => c.isAlphanum || c == '_') &&
      !name.isReservedParamName

/-- A query compiled for Postgres. `sql` holds a numbered placeholder for each slot, in order. -/
structure Prepared (params : List (String × SqlType)) (s : Schema) where
  /-- The SQL text. -/
  sql : String
  /-- What fills `$1`, `$2` and so on. -/
  slots : List Slot
  /-- Every named slot is a declared parameter that is never null. -/
  bound : Slot.allBound params slots = true

instance {params : List (String × SqlType)} {s : Schema} : BEq (Prepared params s) where
  beq first second := first.sql == second.sql && first.slots == second.slots

/-- The slot and the cast for one compiled parameter. lean-linq writes a named parameter with a
null value, and its name follows the `:` prefix. -/
def slotOf (params : List (String × SqlType)) (entry : String × SqlValue) :
    Except PrepareError (Slot × String) :=
  match literal? entry.2 with
  | some (text, type) => .ok (.literal text, type)
  | none =>
    let name := String.ofList (entry.1.toList.drop 1)
    if !plainName name then .error (.name name)
    else
      match params.find? (·.1 == name) with
      | some (_, type) =>
        if type.nullable then .error (.nullable name) else .ok (.named name, pgType type.ty)
      | none => .error (.unknown entry.1)

/-- The first text in `names` that occurs again later. -/
def repeated? : List String → Option String
  | [] => none
  | name :: rest => if rest.contains name then some name else repeated? rest

/-- The slots of `compiled`, and the SQL text with numbered placeholders. -/
def wire (params : List (String × SqlType)) (compiled : CompiledSql) :
    Except PrepareError (String × List Slot) := do
  let slots ← compiled.params.toList.mapM (slotOf params)
  if let some placeholder := repeated? (compiled.params.toList.map (·.1)) then
    throw (.clash placeholder)
  let entries :=
    (compiled.params.toList.zip slots).zipIdx.map fun ((entry, _, type), index) =>
      (entry.1, "$" ++ Text.nat (index + 1) ++ "::" ++ type)
  return (Wire.placeholders compiled.sql entries, slots.map (·.1))

/-- The SQL text and the slots for `q`, before the check that makes them a `Prepared`. -/
def Query.wire? {c : Ctx} {s : Schema} (q : Query c s) : Except PrepareError (String × List Slot) :=
  match q.toSqlChecked .postgres with
  | .error refusal => .error (.compile (toString refusal))
  | .ok compiled => wire c.params compiled

/-- `q` compiled for Postgres. It takes no parameter value. -/
def Query.prepare? {c : Ctx} {s : Schema} (q : Query c s) :
    Except PrepareError (Prepared c.params s) := do
  let (sql, slots) ← Query.wire? q
  if bound : Slot.allBound c.params slots = true then
    return ⟨sql, slots, bound⟩
  else
    throw (.unknown "")

/-- The parameters that `q` declares. `prepared%` reads them to name its arguments. -/
def Query.params {c : Ctx} {s : Schema} (_ : Query c s) : List (String × SqlType) :=
  c.params

/-- `q` compiled for Postgres, given that it can be. The `prepare%` term writes this, with a proof
that Lean's kernel finds by running `Query.prepare?`. So a query that can't be prepared fails the
build, and the text is whatever `Query.prepare?` gives. -/
def Query.prepared {c : Ctx} {s : Schema} (q : Query c s)
    (ok : (Query.prepare? q).toOption.isSome = true) : Prepared c.params s :=
  match found : Query.prepare? q with
  | .ok p => p
  | .error _ => by simp [found, Except.toOption] at ok

/-- `Query.prepared` gives what `Query.prepare?` gives. -/
theorem Query.prepare?_prepared {c : Ctx} {s : Schema} (q : Query c s)
    (ok : (Query.prepare? q).toOption.isSome = true) :
    Query.prepare? q = .ok (Query.prepared q ok) := by
  unfold Query.prepared
  split
  · assumption
  · next found => simp [found, Except.toOption] at ok

/-- The text of the parameter `name` in `env`, or `none` when `env` has no such value. -/
def paramText? {params : List (String × SqlType)} (env : ParamEnv params) (name : String) :
    Option String :=
  (env.toCells.find? (·.1 == name)).bind fun (_, ⟨type, cell⟩) => cell.map (Driver.cellText type)

/-- A parameter that `params` declares as never null has a text in every `env`. -/
theorem paramText?_isSome {params : List (String × SqlType)} (env : ParamEnv params) (name : String)
    (bound : boundIn params name = true) : (paramText? env name).isSome = true := by
  induction env with
  | nil => simp [boundIn] at bound
  | @cons n c ps value rest ih =>
    unfold paramText? ParamEnv.toCells
    unfold boundIn at bound
    by_cases same : n == name
    · obtain ⟨prim, nullable⟩ := c
      simp only [List.find?_cons, same] at bound ⊢
      cases nullable <;> simp_all [SqlType.toNullable]
    · simp only [List.find?_cons, same] at bound ⊢
      exact ih bound

/-- The text that fills `slot`. A named slot of a `Prepared` always has a text in `env`, by
`Prepared.slot_filled`, so the empty default is never sent. -/
def Slot.text {params : List (String × SqlType)} (env : ParamEnv params) : Slot → String
  | .literal text => text
  | .named name => (paramText? env name).getD ""

/-- The statement that runs `p` with the values in `env`. -/
def Prepared.statement {params : List (String × SqlType)} {s : Schema} (p : Prepared params s)
    (env : ParamEnv params) : Statement :=
  { sql := p.sql, params := (p.slots.map (Slot.text env)).toArray }

/-- Every named slot of a prepared query has a text in every `env`. -/
theorem Prepared.slot_filled {params : List (String × SqlType)} {s : Schema} (p : Prepared params s)
    (env : ParamEnv params) (name : String) (listed : Slot.named name ∈ p.slots) :
    (paramText? env name).isSome = true := by
  have bound := p.bound
  simp only [Slot.allBound, List.all_eq_true] at bound
  exact paramText?_isSome env name (bound _ listed)

/-- Two requests send the same SQL text, whatever values their parameters hold. -/
theorem Prepared.statement_sql {params : List (String × SqlType)} {s : Schema}
    (p : Prepared params s) (env env' : ParamEnv params) :
    (p.statement env).sql = (p.statement env').sql := by simp [Prepared.statement]

/-- Why a prepared query gave no rows. -/
inductive QueryError where
  /-- The database refused the statement. -/
  | refused (error : DbError)
  /-- A row didn't fit the query's schema. -/
  | unreadable (detail : String)
  deriving Repr

/-- One cell read as a value of column `name`. A null in a column that is never null is an error. -/
def readCell (name : String) (type : SqlType) (cell : Option String) : Except String type.interp :=
  match type, cell with
  | ⟨_, true⟩, none => .ok none
  | ⟨prim, true⟩, some text => Driver.parseCell prim text
  | ⟨_, false⟩, none => .error s!"a null in column {name}, which is never null"
  | ⟨prim, false⟩, some text => do
    match ← Driver.parseCell prim text with
    | some value =>
      .ok value
    | none =>
      .error s!"a null in column {name}, which is never null"

/-- The cells of one row read against `s`. A row with too few or too many cells is an error. -/
def readRow : (s : Schema) → List (Option String) → Except String (Values s)
  | [], [] => .ok .nil
  | [], _ :: _ => .error "a row has more cells than the query's schema"
  | _ :: _, [] => .error "a row has fewer cells than the query's schema"
  | (name, type) :: rest, cell :: cells => do
    let value ← readCell name type cell
    let values ← readRow rest cells
    return .cons value values

/-- The rows of an answer read against the query's schema. -/
def Prepared.rows? {params : List (String × SqlType)} {s : Schema} (_ : Prepared params s)
    (rows : Rows) : Except String (List (Values s)) :=
  rows.toList.mapM fun row => readRow s row.toList

/-- Run `p` with the values in `env`, as one statement that only reads. -/
def Prepared.run {params : List (String × SqlType)} {s : Schema} (p : Prepared params s)
    (env : ParamEnv params) : Eff (Except QueryError (List (Values s))) := do
  match ← query? (p.statement env) with
  | .error error =>
    return .error (.refused error)
  | .ok rows =>
    match p.rows? rows with
    | .ok values =>
      return .ok values
    | .error detail =>
      return .error (.unreadable detail)

end Espal
