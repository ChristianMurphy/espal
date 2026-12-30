/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalQuery.Prepared
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.Term

/-!
# Preparing a query while the program builds

`prepare% q` is the `Prepared` for the query `q`. Lean's kernel runs `Query.prepare?` on `q` as the
program builds, so a query that can't be prepared is a build error. The SQL text itself is computed
once when the program starts, by that same function.

`prepared% q` is a function that runs the query. It takes one argument for each named parameter,
under the parameter's name. An argument has the Lean type that lean-linq gives the parameter's SQL
type. A `decimal` is an `Int` that counts thousandths, so `5` sends `0.005`. A `dateTime` and a
`guid` are a `String`.

```
def usersInOrg := prepared% usersInOrgQuery

example : Eff _ := usersInOrg (org := 7)
```
-/

open Lean Elab Term Meta

namespace Espal

/-- The `Prepared` for a query, with a proof found while the program builds that the query can be
prepared. -/
syntax (name := prepareTerm) "prepare% " term:max : term

/-- A function that runs a query, with one argument for each named parameter. -/
syntax (name := preparedTerm) "prepared% " term:max : term

/-- `prepare% q` as a term that the kernel checks. -/
meta def prepareSyntax (query : Term) : TermElabM Term :=
  `(Espal.Query.prepared $query (by set_option maxRecDepth 100000 in decide +kernel))

/-- A proof, checked by the kernel, that `Query.prepare?` refuses the query. -/
meta def refusedSyntax (query : Term) : TermElabM Term :=
  `((by set_option maxRecDepth 100000 in decide +kernel :
      (Espal.Query.prepare? $query).toOption.isSome = false))

/-- Elaborates `prepare% q`. -/
@[term_elab prepareTerm]
public meta def elabPrepare : TermElab := fun stx expected? => do
  let query : Term := ⟨stx[1]⟩
  -- An error in the query itself is reported as it is, and only the proof's failure is reworded.
  withoutErrToSorry do
      discard <| elabTerm query none
      synthesizeSyntheticMVarsNoPostponing
  try
    withoutErrToSorry do
        let term ← elabTerm (← prepareSyntax query) expected?
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars term
  catch failure =>
    -- The failed proof's own message doesn't say whether the kernel found `false` or got stuck, so
    -- a second proof asks for `false`.
    let refused ←
      try
        withoutErrToSorry do
            let term ← elabTerm (← refusedSyntax query) none
            synthesizeSyntheticMVarsNoPostponing
            discard <| instantiateMVars term
            pure true
      catch _ =>
        pure false
    if refused then
      throwErrorAt query "`Query.prepare?` refuses this query, so it can't be prepared for \
        Postgres.\n`#eval Espal.Query.prepare? q` shows why. A nullable parameter is one cause."
    else
      throwErrorAt query "Lean's kernel couldn't run `Query.prepare?` on this query while the \
        program builds.\nThe query has to be a closed term, so it can't use a variable.\n\
        {failure.toMessageData}"

/-- The Lean type of a parameter that is never null, by the name of its `SqlPrim`. -/
meta def leanType? : Name → Option Name
  | ``LeanLinq.SqlPrim.int => some ``Int
  | ``LeanLinq.SqlPrim.long => some ``Int
  | ``LeanLinq.SqlPrim.double => some ``Float
  | ``LeanLinq.SqlPrim.decimal => some ``Int
  | ``LeanLinq.SqlPrim.string => some ``String
  | ``LeanLinq.SqlPrim.bool => some ``Bool
  | ``LeanLinq.SqlPrim.dateTime => some ``String
  | ``LeanLinq.SqlPrim.guid => some ``String
  | _ => none

/-- The name and the Lean type of each parameter in `params`, a `List (String × SqlType)`. `fuel`
bounds how many parameters it reads. -/
meta def readParams : (fuel : Nat) → (params : Expr) → MetaM (Array (String × Name))
  | 0, _ => throwError "the query has more parameters than `prepared%` reads"
  | fuel + 1, params => do
    let params ← whnf params
    match params.getAppFnArgs with
    | (``List.nil, _) =>
      return #[]
    | (``List.cons, #[_, head, tail]) =>
      let head ← whnf head
      let .lit (.strVal name) ←
        whnf (← mkAppM ``Prod.fst #[head]) | throwError "a parameter's name isn't a string literal"
      let type ← whnf (← mkAppM ``Prod.snd #[head])
      let prim ← whnf (← mkAppM ``LeanLinq.SqlType.ty #[type])
      let some leanType := leanType? prim.constName
        | throwError "the parameter `{name}` has a type that `prepared%` doesn't know"
      return #[(name, leanType)] ++ (← readParams fuel tail)
    | _ =>
      throwError "the query's parameters aren't a list that Lean can read"

/-- Elaborates `prepared% q`. -/
@[term_elab preparedTerm]
public meta def elabPrepared : TermElab := fun stx expected? => do
  let query : Term := ⟨stx[1]⟩
  let declared ← elabTerm (← `(Espal.Query.params $query)) none
  synthesizeSyntheticMVarsNoPostponing
  let params ← readParams 256 (← instantiateMVars declared)
  let names := params.map fun (name, _) => mkIdent (Name.mkSimple name)
  let types := params.map fun (_, type) => mkCIdent type
  let env ←
    names.foldrM (fun name rest => `(LeanLinq.ParamEnv.cons $name $rest))
        (← `(LeanLinq.ParamEnv.nil))
  let binders ←
    (names.zip types).mapM fun (name, type) => `(Lean.Parser.Term.funBinder| ($name : $type))
  -- The query is elaborated outside the binders, so an argument's name can't capture a name in it.
  let term ←
    if binders.isEmpty then
      `(Espal.Prepared.run (prepare% $query) $env)
    else
      `(let prepared := prepare% $query
          fun $binders* => Espal.Prepared.run prepared $env)
  elabTerm term expected?

end Espal
