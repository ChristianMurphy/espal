/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import LeanLinq.Freer

/-!
# Effects as data

A handler asks for the time, a random number, a log line or a database statement by returning a
program. It has no `IO` access. An interpreter answers each request, so the same program runs
against the real world or against a `World` that a test supplies.

`Eff α` is such a program. It is a monad, so handlers use `do` notation. `Eff.eval` runs one
against a `World`, and the `Eff.eval_` theorems say how that run follows the program's steps. A
handler's result therefore depends only on the program and on what the `World` answers.

`query` and `statement` fail the request when the database refuses them. `query?` and `statement?`
return the refusal as a `DbError`, so a handler can answer a repeated key with its own error.
`atomically` sends several statements that take effect together or not at all. `atomically_ok`
and `atomically_error` say what a `World` records for a batch.

`Costs x n` says that `x` sends at most `n` statements on every path. The `budget` tactic proves
it by following the program's structure, and `Costs.sent_le` shows that a run against any `World`
stays within a proved bound.

The program type is lean-linq's `FreerD`, from `LeanLinq.Freer`. lean-linq carries a cost
bound in the program's type. Espal leaves that index empty and proves `Costs` beside the handler,
so `Eff` is an ordinary monad.

`Eff` has no `LawfulMonad` instance. The two sides of a monad law evaluate to the same result, by
`Eff.eval_bind`, but they are different program values.
-/

@[expose] public section

namespace Espal

open LeanLinq

/-! ## Folding a sequence -/

/-- Running `x` and then `k` on its result gives what running their sequence gives. -/
theorem foldSt_bindS {E : Type → Type 1} {spec : EffWp E} {ε S : Type}
    (h : {β : Type} → E β → S → Except ε (β × S)) {α β : Type} {w₂ : α → Wp β} :
    {w : Wp α} →
      (x : FreerD E spec α w) →
      (k : (a : α) → FreerD E spec β (w₂ a)) →
      (s : S) →
      FreerD.foldSt h (FreerD.bindS x k) s =
        (FreerD.foldSt h x s).bind fun r => FreerD.foldSt h (k r.1) r.2
  | _, .pure _, _, _ => rfl
  | _, .bindE e f, k, s => by
    simp only [FreerD.bindS, FreerD.foldSt]
    cases h e s with
    | error err => rfl
    | ok r => exact foldSt_bindS h (f r.1) k r.2
  | _, .weaken _ x, k, s => by
    simp only [FreerD.bindS, FreerD.foldSt]
    exact foldSt_bindS h x k s

/-! ## The operations a handler may ask for -/

/-- One database statement, as SQL text and its bind parameters. -/
structure Statement where
  /-- The SQL text, with a placeholder for each parameter. -/
  sql : String
  /-- The value of each parameter, in order. -/
  params : Array String := #[]
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The rows a statement returns. Each cell is text, or `none` for a null. -/
abbrev Rows :=
  Array (Array (Option String))

/-- Why the database refused a statement. The named cases are the ones a handler can act on. -/
inductive DbError where
  /-- A row would repeat a value that `constraint` keeps unique. -/
  | unique (constraint : String)
  /-- A row would break the foreign key `constraint`. -/
  | foreignKey (constraint : String)
  /-- A row would hold a null in `column`, which allows none. -/
  | notNull (column : String)
  /-- A row would break the check `constraint`. -/
  | check (constraint : String)
  /-- The transaction can't be placed in order with others, and may succeed when sent again. -/
  | serialization
  /-- The database stopped the statement to end a deadlock. -/
  | deadlock
  /-- The statement ran past its time limit. -/
  | timeout
  /-- Any other refusal, with its SQLSTATE code and the database's message. The message can quote
  values from a row, so a handler keeps it out of its response. -/
  | other (state message : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The error for a refusal with the SQLSTATE code `state`. `detail` is the constraint or column
the database named, which the cases that hold one take. -/
def DbError.ofState (state detail message : String) : DbError :=
  if state == "23505" then .unique detail
  else
    if state == "23503" then .foreignKey detail
    else
      if state == "23502" then .notNull detail
      else
        if state == "23514" then .check detail
        else
          if state == "40001" then .serialization
          else
            if state == "40P01" then .deadlock
            else if state == "57014" then .timeout else .other state message

/-- What the database answers to one statement: its rows, or why it refused. -/
abbrev Answer :=
  Except DbError Rows

/-- Lean has no equality test for `Except`, and a test compares an answer with the one it
expects. -/
instance {α : Type} [DecidableEq α] : DecidableEq (Except DbError α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

instance {α : Type} [DecidableEq α] : BEq (Except DbError α) :=
  ⟨fun a b => decide (a = b)⟩

/-- A key that marks one attempt at a write, so a retry of the same attempt writes nothing more. -/
structure IdempotencyKey where
  /-- Names the operation, such as `orders.place`, so one key can't clash across two of them. -/
  scope : String
  /-- The client's key. -/
  key : String
  /-- The key isn't empty and takes at most 255 bytes. -/
  fits : 0 < key.utf8ByteSize ∧ key.utf8ByteSize ≤ 255
  deriving Repr

instance : DecidableEq IdempotencyKey := fun a b =>
  if h : a.scope = b.scope ∧ a.key = b.key then
    isTrue
      (match a, b, h with
      | ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨rfl, rfl⟩ => rfl)
  else isFalse fun e => h (e ▸ ⟨rfl, rfl⟩)

/-- The key for `text` under `scope`, or `none` when `text` is empty or longer than 255 bytes. -/
def IdempotencyKey.ofString? (scope text : String) : Option IdempotencyKey :=
  if fits : 0 < text.utf8ByteSize ∧ text.utf8ByteSize ≤ 255 then some ⟨scope, text, fits⟩ else none

/-- The constraint that keeps a key unique in its table. A refusal that names it means the key was
used before. -/
def IdempotencyKey.constraint : String :=
  "espal_idempotency_keys_once"

/-- Creates the table of used keys, unless it exists. An app runs the list with `atomically`
before it serves requests.

The database fills `tenant` from the transaction's `espal.tenant` setting, and a request with no
tenant records the empty text. Two tenants can then use one key in one scope. The policy shows a
request its own tenant's keys only. -/
def IdempotencyKey.table : List Statement :=
  [⟨"create table if not exists espal_idempotency_keys (tenant text not null default \
      coalesce(current_setting('espal.tenant', true), ''), scope text not null, key text not \
      null, created_at timestamptz not null default now(), constraint \
      espal_idempotency_keys_once primary key (tenant, scope, key))",
      #[]⟩,
    ⟨"alter table espal_idempotency_keys enable row level security", #[]⟩,
    ⟨"alter table espal_idempotency_keys force row level security", #[]⟩,
    ⟨"drop policy if exists espal_idempotency_keys_tenant on espal_idempotency_keys", #[]⟩,
    ⟨"create policy espal_idempotency_keys_tenant on espal_idempotency_keys \
      using (tenant = coalesce(current_setting('espal.tenant', true), '')) \
      with check (tenant = coalesce(current_setting('espal.tenant', true), ''))",
      #[]⟩]

/-- Records the key as used. The database refuses it for a key that the same tenant already
recorded in the same scope. -/
def IdempotencyKey.statement (key : IdempotencyKey) : Statement :=
  ⟨"insert into espal_idempotency_keys (scope, key) values ($1, $2)", #[key.scope, key.key]⟩

/-- What a write under an idempotency key did. -/
inductive Once where
  /-- The key was new. The statements took effect, and these are the rows of each. -/
  | fresh (rows : List Rows)
  /-- The key was used before, and nothing took effect this time. -/
  | repeated
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What a batch that began with a key's statement means for the write. A unique refusal that
names the key's constraint is a repeat, and any other refusal stays a refusal. -/
def Once.ofBatch : Except DbError (List Rows) → Except DbError Once
  | .ok rows => .ok (.fresh rows.tail)
  | .error (.unique name) =>
    if name == IdempotencyKey.constraint then .ok .repeated else .error (.unique name)
  | .error error => .error error

/-- What a handler may ask for. The index is the type of the answer. -/
inductive Op : Type → Type 1 where
  /-- The time, in milliseconds since the Unix epoch. -/
  | now : Op Nat
  /-- A random number, asked for between `lo` and `hi`. -/
  | random (lo hi : Nat) : Op Nat
  /-- Writes one line to the log. -/
  | log (line : String) : Op Unit
  /-- Sends one statement that only reads to the database. -/
  | query (s : Statement) : Op Rows
  /-- Sends one statement that may write to the database. -/
  | statement (s : Statement) : Op Rows
  /-- Sends one statement that only reads, and returns a refusal instead of failing. -/
  | query? (s : Statement) : Op Answer
  /-- Sends one statement that may write, and returns a refusal instead of failing. -/
  | statement? (s : Statement) : Op Answer
  /-- Sends statements that take effect together or not at all. -/
  | atomically (ss : List Statement) : Op (Except DbError (List Rows))
  /-- Sends statements that take effect together, and only when `key` wasn't used before. -/
  | once (key : IdempotencyKey) (ss : List Statement) : Op (Except DbError Once)

/-- What an operation costs. A statement costs one, whether it reads or writes, and a batch costs
one for each of its statements. A write under a key costs one more, for the key's own statement.
The others cost nothing. -/
def Op.cost : {β : Type} → Op β → Nat
  | _, .query _ => 1
  | _, .statement _ => 1
  | _, .query? _ => 1
  | _, .statement? _ => 1
  | _, .atomically ss => ss.length
  | _, .once _ ss => ss.length + 1
  | _, _ => 0

/-- Whether an operation leaves the database as it was. `statement`, `statement?`, `atomically`
and `once` may change it. -/
def Op.reads : {β : Type} → Op β → Bool
  | _, .statement _ => false
  | _, .statement? _ => false
  | _, .atomically _ => false
  | _, .once _ _ => false
  | _, _ => true

/-- The spec of every operation is empty, since `Costs` holds the bound. -/
def opWp : EffWp Op := fun _ => Wp.triv _

/-- A program that may read the clock, draw random numbers, log and send statements. -/
def Eff (α : Type) : Type 1 :=
  FreerD Op opWp α (Wp.triv α)

/-- The program that asks for `e` and returns its answer. -/
def Eff.lift {β : Type} (e : Op β) : Eff β :=
  FreerD.weaken (fun _ _ _ h => h.elim) (FreerD.liftE e)

instance : Monad Eff where
  pure a := FreerD.weaken (fun _ _ _ h => h.elim) (.pure a)
  bind x k := FreerD.bindS x k

/-- The time, in milliseconds since the Unix epoch. -/
def now : Eff Nat :=
  .lift .now

/-- A random number, asked for between `lo` and `hi`. -/
def random (lo hi : Nat) : Eff Nat :=
  .lift (.random lo hi)

/-- Writes `line` to the log. -/
def log (line : String) : Eff Unit :=
  .lift (.log line)

/-- Sends `s` to the database and returns its rows. `s` must only read. A handler behind a `GET`
row may send statements this way and no other. -/
def query (s : Statement) : Eff Rows :=
  .lift (.query s)

/-- Sends `s` to the database and returns its rows. `s` may write. -/
def statement (s : Statement) : Eff Rows :=
  .lift (.statement s)

/-- Sends `s` as `query` does. A refusal by the database comes back as a value, where `query`
fails the request. -/
def query? (s : Statement) : Eff Answer :=
  .lift (.query? s)

/-- Sends `s` as `statement` does. A refusal by the database comes back as a value, where
`statement` fails the request. -/
def statement? (s : Statement) : Eff Answer :=
  .lift (.statement? s)

/-- Sends `ss` so that they take effect together or not at all, and returns the rows of each. When
the database refuses one, none takes effect, and the refusal comes back. The statements can't
depend on each other's rows, since they are all sent before the first answer. -/
def atomically (ss : List Statement) : Eff (Except DbError (List Rows)) :=
  .lift (.atomically ss)

/-- Sends `ss` so that they take effect together, and only when `key` wasn't used before. A first
use gives `.fresh` with the rows of each statement and records the key with them. A later use
gives `.repeated` and changes nothing, so a client that retries can't write twice. -/
def once (key : IdempotencyKey) (ss : List Statement) : Eff (Except DbError Once) :=
  .lift (.once key ss)

/-! ## Running against a supplied world -/

/-- What the outside answers during one request. -/
structure World where
  /-- The time every `now` reads. -/
  clock : Nat
  /-- The numbers `random` draws, in order. Once they run out, a draw gives its lower bound. -/
  dice : List Nat := []
  /-- The lines logged so far, oldest first. -/
  logs : List String := []
  /-- What the next statements get, in order. Once the answers run out, a statement gets no
  rows. -/
  answers : List Answer := []
  /-- The statements sent so far, oldest first. -/
  sent : List Statement := []
  /-- The statements sent so far that may write, oldest first. -/
  written : List Statement := []
  /-- The statements that may write and took effect, oldest first. -/
  committed : List Statement := []
  /-- The idempotency keys that took effect, oldest first. -/
  keys : List IdempotencyKey := []
  deriving Repr, BEq, DecidableEq

/-- What a batch gets from `answers`, and the answers left. Each statement takes one answer, up to
the first refusal. The statements after a refusal take none, since the database skips them. -/
def batch : List Statement → List Answer → Except DbError (List Rows) × List Answer
  | [], answers => (.ok [], answers)
  | _ :: ss, answers =>
    match answers.headD (.ok #[]) with
    | .error e => (.error e, answers.tail)
    | .ok rows => ((batch ss answers.tail).1.map (rows :: ·), (batch ss answers.tail).2)

/-- The rows of an answer, with none for a refusal. -/
def Answer.rows (answer : Answer) : Rows :=
  (answer.toOption).getD #[]

/-- The answer of `world` to one operation, and the world after it. A `query` or `statement` reads
a scripted refusal as no rows, since a run against a world can't fail. -/
def Op.answer : {β : Type} → Op β → World → β × World
  | _, .now, world => (world.clock, world)
  | _, .random lo _, world => (world.dice.headD lo, { world with dice := world.dice.tail })
  | _, .log line, world => ((), { world with logs := world.logs ++ [line] })
  | _, .query s, world =>
    (Answer.rows (world.answers.headD (.ok #[])),
      { world with
        answers := world.answers.tail, sent := world.sent ++ [s] })
  | _, .statement s, world =>
    (Answer.rows (world.answers.headD (.ok #[])),
      { world with
        answers := world.answers.tail, sent := world.sent ++ [s], written := world.written ++ [s]
        committed :=
          if (world.answers.headD (.ok #[])).isOk then world.committed ++ [s]
          else world.committed })
  | _, .query? s, world =>
    (world.answers.headD (.ok #[]),
      { world with
        answers := world.answers.tail, sent := world.sent ++ [s] })
  | _, .statement? s, world =>
    (world.answers.headD (.ok #[]),
      { world with
        answers := world.answers.tail, sent := world.sent ++ [s], written := world.written ++ [s]
        committed :=
          if (world.answers.headD (.ok #[])).isOk then world.committed ++ [s]
          else world.committed })
  | _, .atomically ss, world =>
    ((batch ss world.answers).1,
      { world with
        answers := (batch ss world.answers).2, sent := world.sent ++ ss
        written := world.written ++ ss
        committed :=
          if (batch ss world.answers).1.isOk then world.committed ++ ss else world.committed })
  | _, .once key ss, world =>
    (if world.keys.contains key then .ok .repeated
      else (batch (key.statement :: ss) world.answers).1.map (.fresh ·.tail),
      { world with
        answers :=
          if world.keys.contains key then world.answers
          else (batch (key.statement :: ss) world.answers).2
        sent := world.sent ++ key.statement :: ss, written := world.written ++ key.statement :: ss
        committed :=
          if !world.keys.contains key && (batch (key.statement :: ss) world.answers).1.isOk then
            world.committed ++ key.statement :: ss
          else world.committed
        keys :=
          if !world.keys.contains key && (batch (key.statement :: ss) world.answers).1.isOk then
            world.keys ++ [key]
          else world.keys })

/-- The result of a program with any index against `world`, and the world after it. -/
def run {α : Type} {w : Wp α} (x : FreerD Op opWp α w) (world : World) : α × World :=
  match FreerD.foldSt (ε := Empty) (fun e s => .ok (Op.answer e s)) x world with
  | .ok result => result

/-- A sequence runs its first part, then the rest on that result and that world. -/
theorem run_bindS {α β : Type} {w : Wp α} {w₂ : α → Wp β} (x : FreerD Op opWp α w)
    (k : (a : α) → FreerD Op opWp β (w₂ a)) (world : World) :
    run (FreerD.bindS x k) world = run (k (run x world).1) (run x world).2 := by
  unfold run
  rw [foldSt_bindS]
  cases FreerD.foldSt (ε := Empty) (fun e s => .ok (Op.answer e s)) x world with
  | error e => exact e.elim
  | ok r => rfl

/-- The result of `x` against `world`, and the world after it. -/
def Eff.eval {α : Type} (x : Eff α) (world : World) : α × World :=
  run x world

/-- The result of `x` against `world`, without the world after it. Tests read a reply this way. -/
def Eff.value {α : Type} (x : Eff α) (world : World := { clock := 0 }) : α :=
  (x.eval world).1

/-- A program that only returns a value leaves the world as it was. -/
@[simp]
theorem Eff.eval_pure {α : Type} (a : α) (world : World) :
    (pure a : Eff α).eval world = (a, world) :=
  rfl

/-- `now` reads the world's clock. -/
@[simp]
theorem Eff.eval_now (world : World) : now.eval world = (world.clock, world) :=
  rfl

/-- `random` takes the next number, or its lower bound once none is left. -/
@[simp]
theorem Eff.eval_random (lo hi : Nat) (world : World) :
    (random lo hi).eval world = (world.dice.headD lo, { world with dice := world.dice.tail }) :=
  rfl

/-- `log` adds its line after the lines already logged. -/
@[simp]
theorem Eff.eval_log (line : String) (world : World) :
    (log line).eval world = ((), { world with logs := world.logs ++ [line] }) :=
  rfl

/-- `query` takes the rows of the next answer, or none once no answer is left, and records what
it sent. -/
@[simp]
theorem Eff.eval_query (s : Statement) (world : World) :
    (query s).eval world =
      (Answer.rows (world.answers.headD (.ok #[])),
        { world with
          answers := world.answers.tail, sent := world.sent ++ [s] }) :=
  rfl

/-- `statement` does what `query` does, and records its statement as one that may write. The
statement took effect unless its answer was a refusal. -/
@[simp]
theorem Eff.eval_statement (s : Statement) (world : World) :
    (statement s).eval world =
      (Answer.rows (world.answers.headD (.ok #[])),
        { world with
          answers := world.answers.tail, sent := world.sent ++ [s], written := world.written ++ [s]
          committed :=
            if (world.answers.headD (.ok #[])).isOk then world.committed ++ [s]
            else world.committed }) :=
  rfl

/-- `query?` takes the next answer whole, refusal included, and records what it sent. -/
@[simp]
theorem Eff.eval_query? (s : Statement) (world : World) :
    (query? s).eval world =
      (world.answers.headD (.ok #[]),
        { world with
          answers := world.answers.tail, sent := world.sent ++ [s] }) :=
  rfl

/-- `statement?` takes the next answer whole, and its statement took effect unless that answer was
a refusal. -/
@[simp]
theorem Eff.eval_statement? (s : Statement) (world : World) :
    (statement? s).eval world =
      (world.answers.headD (.ok #[]),
        { world with
          answers := world.answers.tail, sent := world.sent ++ [s], written := world.written ++ [s]
          committed :=
            if (world.answers.headD (.ok #[])).isOk then world.committed ++ [s]
            else world.committed }) :=
  rfl

/-- `atomically` records every statement as sent, and as taking effect only when none was
refused. -/
@[simp]
theorem Eff.eval_atomically (ss : List Statement) (world : World) :
    (atomically ss).eval world =
      ((batch ss world.answers).1,
        { world with
          answers := (batch ss world.answers).2, sent := world.sent ++ ss
          written := world.written ++ ss
          committed :=
            if (batch ss world.answers).1.isOk then world.committed ++ ss else world.committed }) :=
  rfl

/-- A batch that wasn't refused has the rows of each of its statements. -/
theorem batch_length (ss : List Statement) (answers : List Answer) (rows : List Rows)
    (h : (batch ss answers).1 = .ok rows) : rows.length = ss.length := by
  induction ss generalizing answers rows with
  | nil =>
    cases h
    rfl
  | cons s ss ih =>
    unfold batch at h
    split at h
    · cases h
    · cases hrest : (batch ss (answers.tail)).1 with
      | error e => simp [hrest, Except.map] at h
      | ok rest =>
        simp only [hrest, Except.map, Except.ok.injEq] at h
        subst h
        simp [ih _ _ hrest]

/-- A batch that the database accepts returns the rows of each statement, and all of its statements
take effect. -/
theorem atomically_ok (ss : List Statement) (world : World) (rows : List Rows)
    (h : ((atomically ss).eval world).1 = .ok rows) :
    rows.length = ss.length ∧ ((atomically ss).eval world).2.committed = world.committed ++ ss := by
  simp only [Eff.eval_atomically] at h ⊢
  exact ⟨batch_length ss world.answers rows h, by simp [h, Except.isOk, Except.toBool]⟩

/-- A batch with a refused statement leaves the database as it was. -/
theorem atomically_error (ss : List Statement) (world : World) (e : DbError)
    (h : ((atomically ss).eval world).1 = .error e) :
    ((atomically ss).eval world).2.committed = world.committed := by
  simp only [Eff.eval_atomically] at h ⊢
  simp [h, Except.isOk, Except.toBool]

/-- A sequence runs its first part, then the rest on that result and that world. -/
theorem Eff.eval_bind {α β : Type} (x : Eff α) (f : α → Eff β) (world : World) :
    (x >>= f).eval world = (f (x.eval world).1).eval (x.eval world).2 :=
  run_bindS x f world

/-- Mapping a function over a program applies it to the result and leaves the world alone. -/
@[simp]
theorem Eff.eval_map {α β : Type} (f : α → β) (x : Eff α) (world : World) :
    (f <$> x).eval world = (f (x.eval world).1, (x.eval world).2) := by
  show (x >>= fun a => pure (f a)).eval world = _
  rw [Eff.eval_bind]
  rfl

end Espal
