/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Interleaving
public import EspalCore.Once

/-!
# Interleaved attempts answer as `once` does, one at a time

`Espal.Interleaving` says which states interleaved transactions reach. `once` says what one write
answers against a `World`. `linearizable` ties them. For every interleaving, some world gives each
finished attempt the same ending when `once` runs the attempts one at a time, in the order they
finished. That world ends up holding the keys the model committed.

`Run` is `Reachable` with a log of the attempts that finished. `Run.reachable` and `Reachable.run`
show that the log adds no restriction.

The theorem picks the world's answers, so it makes no claim about what a database returns. It
compares endings, and leaves out the rows of a fresh write and the error of a failed one.
-/

@[expose] public section

namespace Espal.Interleaving

/-- How a finished attempt ended. -/
inductive Finish where
  /-- Its key was new, and its writes took effect. -/
  | fresh
  /-- Its key was used before. -/
  | repeated
  /-- It was refused or rolled back, and recorded no key. -/
  | failed
  deriving DecidableEq, Repr

/-- How an attempt in this phase ended, or `none` while it runs. -/
def Phase.finish : Phase → Option Finish
  | .committed => some .fresh
  | .repeated => some .repeated
  | .aborted => some .failed
  | _ => none

/-- What an answer of `once` means for the attempt. -/
def Finish.ofAnswer : Except DbError Once → Finish
  | .ok (.fresh _) => .fresh
  | .ok .repeated => .repeated
  | .error _ => .failed

variable {Attempt Key : Type} [DecidableEq Attempt]

/-- `Reachable` with a log of the attempts that finished, oldest first. -/
inductive Run (key : Attempt → Key) : List (Attempt × Finish) → State Attempt Key → Prop
  /-- No attempt has started or finished. -/
  | init : Run key [] State.init
  /-- A step that finishes no attempt. -/
  |
  quiet (log : List (Attempt × Finish)) (s t : State Attempt Key) :
    Run key log s → Step key s t → (∀ a, (t.phase a).finish = (s.phase a).finish) → Run key log t
  /-- A step that finishes `a` with `f`. -/
  |
  finish (log : List (Attempt × Finish)) (s t : State Attempt Key) (a : Attempt) (f : Finish) :
    Run key log s →
      Step key s t →
      (s.phase a).finish = none → (t.phase a).finish = some f → Run key (log ++ [(a, f)]) t

/-- The answers of `once` for each attempt in order, one after another, and the world after. -/
def replay (key : Attempt → IdempotencyKey) (ss : Attempt → List Statement) :
    List Attempt → World → List (Except DbError Once) × World
  | [], world => ([], world)
  | a :: rest, world =>
    (((once (key a) (ss a)).eval world).1 ::
        (replay key ss rest ((once (key a) (ss a)).eval world).2).1,
      (replay key ss rest ((once (key a) (ss a)).eval world).2).2)

/-- A run's state is reachable. -/
theorem Run.reachable (key : Attempt → Key) (log : List (Attempt × Finish)) (s : State Attempt Key)
    (h : Run key log s) : Reachable key s := by
  induction h with
  | init => exact .init
  | quiet _ s t _ st _ ih => exact .step s t ih st
  | finish _ s t _ _ _ st _ _ ih => exact .step s t ih st

/-- Every reachable state has a run. -/
theorem Reachable.run (key : Attempt → Key) (s : State Attempt Key) (h : Reachable key s) :
    ∃ log, Run key log s := by
  induction h with
  | init => exact ⟨[], .init⟩
  | step s t _ st ih =>
    obtain ⟨log, run⟩ := ih
    cases st with
    | refuse a idle held =>
      exact
        ⟨_,
          .finish log s _ a .repeated run (.refuse s a idle held) (by grind [Phase.finish])
            (by simp [move, Phase.finish])⟩
    | block a b idle free holds same =>
      exact
        ⟨_, .quiet log s _ run (.block s a b idle free holds same) (by grind [move, Phase.finish])⟩
    | hold a idle free alone =>
      exact ⟨_, .quiet log s _ run (.hold s a idle free alone) (by grind [move, Phase.finish])⟩
    | commit a holds =>
      exact
        ⟨_,
          .finish log s _ a .fresh run (.commit s a holds) (by simp [holds, Phase.finish])
            (by simp [move, Phase.finish])⟩
    | abort a holds =>
      exact
        ⟨_,
          .finish log s _ a .failed run (.abort s a holds) (by simp [holds, Phase.finish])
            (by simp [move, Phase.finish])⟩

/-- The answers that make `replay` end each attempt as `log` says. A fresh attempt gets empty rows
for its key and each statement, and a failed one gets a refusal of its key's statement. -/
def script (ss : Attempt → List Statement) : List (Attempt × Finish) → List Answer
  | [] => []
  | (a, .fresh) :: log => List.replicate ((ss a).length + 1) (.ok #[]) ++ script ss log
  | (_, .repeated) :: log => script ss log
  | (_, .failed) :: log => .error .deadlock :: script ss log

/-- The keys held after `log`, from `keys`. -/
def held (key : Attempt → IdempotencyKey) (keys : List IdempotencyKey) :
    List (Attempt × Finish) → List IdempotencyKey
  | [] => keys
  | (a, .fresh) :: log => held key (keys ++ [key a]) log
  | (_, _) :: log => held key keys log

/-- Each entry of `log` ends as the keys held before it allow. A repeat needs its key held, and
the others need it free. -/
def Fits (key : Attempt → IdempotencyKey) (keys : List IdempotencyKey) :
    List (Attempt × Finish) → Prop
  | [] => True
  | (a, .fresh) :: log => key a ∉ keys ∧ Fits key (keys ++ [key a]) log
  | (a, .repeated) :: log => key a ∈ keys ∧ Fits key keys log
  | (a, .failed) :: log => key a ∉ keys ∧ Fits key keys log

omit [DecidableEq Attempt] in
theorem batch_replicate (ss : List Statement) (rest : List Answer) :
    batch ss (List.replicate ss.length (.ok #[]) ++ rest) =
      (.ok (List.replicate ss.length #[]), rest) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [batch, List.replicate_succ, ih, Except.map]

omit [DecidableEq Attempt] in
/-- A log that fits the world's keys replays to its own endings, uses its script, and leaves the
keys `held` gives. -/
theorem replay_script (key : Attempt → IdempotencyKey) (ss : Attempt → List Statement)
    (log : List (Attempt × Finish)) (world : World) (rest : List Answer)
    (fits : Fits key world.keys log) (answers : world.answers = script ss log ++ rest) :
    (replay key ss (log.map (·.1)) world).1.map Finish.ofAnswer = log.map (·.2) ∧
      (replay key ss (log.map (·.1)) world).2.keys = held key world.keys log ∧
      (replay key ss (log.map (·.1)) world).2.answers = rest := by
  induction log generalizing world with
  | nil => simpa [replay, script, held] using answers
  | cons entry log ih =>
    obtain ⟨a, f⟩ := entry
    cases f with
    | fresh =>
      obtain ⟨free, fits⟩ := fits
      have sent :
        batch ((key a).statement :: ss a) world.answers =
          (.ok (List.replicate ((ss a).length + 1) #[]), script ss log ++ rest) := by
        simpa [answers, script] using
          batch_replicate ((key a).statement :: ss a) (script ss log ++ rest)
      have step :=
        ih ((once (key a) (ss a)).eval world).2
          (by simpa [free, sent, Except.isOk, Except.toBool] using fits) (by simp [free, sent])
      simpa [replay, held, free, sent, Except.isOk, Except.toBool, Except.map,
        Finish.ofAnswer] using step
    | repeated =>
      obtain ⟨used, fits⟩ := fits
      have step :=
        ih ((once (key a) (ss a)).eval world).2 (by simpa [used] using fits)
          (by simpa [used, script] using answers)
      simpa [replay, held, used, Finish.ofAnswer] using step
    | failed =>
      obtain ⟨free, fits⟩ := fits
      have sent :
        batch ((key a).statement :: ss a) world.answers =
          (.error .deadlock, script ss log ++ rest) := by
        simp [answers, script, batch]
      have step :=
        ih ((once (key a) (ss a)).eval world).2
          (by simpa [free, sent, Except.isOk, Except.toBool] using fits) (by simp [free, sent])
      simpa [replay, held, free, sent, Except.isOk, Except.toBool, Except.map,
        Finish.ofAnswer] using step

omit [DecidableEq Attempt] in
theorem held_append (key : Attempt → IdempotencyKey) (keys : List IdempotencyKey)
    (log : List (Attempt × Finish)) (a : Attempt) (f : Finish) :
    held key keys (log ++ [(a, f)]) =
      if f = .fresh then held key keys log ++ [key a] else held key keys log := by
  induction log generalizing keys with
  | nil => cases f <;> simp [held]
  | cons entry log ih =>
    obtain ⟨b, g⟩ := entry
    cases g <;> simp [held, ih]

omit [DecidableEq Attempt] in
theorem fits_append (key : Attempt → IdempotencyKey) (keys : List IdempotencyKey)
    (log : List (Attempt × Finish)) (a : Attempt) (f : Finish) :
    Fits key keys (log ++ [(a, f)]) ↔
      Fits key keys log ∧ (key a ∈ held key keys log ↔ f = .repeated) := by
  induction log generalizing keys with
  | nil => cases f <;> simp [Fits, held]
  | cons entry log ih =>
    obtain ⟨b, g⟩ := entry
    cases g <;> simp [Fits, held, ih, and_assoc]

/-- A run's log fits from no keys, and holds the keys its state committed. -/
theorem Run.fits (key : Attempt → IdempotencyKey) (log : List (Attempt × Finish))
    (s : State Attempt IdempotencyKey) (h : Run key log s) :
    Fits key [] log ∧ ∀ k, k ∈ held key [] log ↔ s.keys k := by
  induction h with
  | init => simp [Fits, held, State.init]
  | quiet log s t run st same ih =>
    refine ⟨ih.1, fun k => ?_⟩
    rw [ih.2 k]
    cases st with
    | commit a holds =>
      have := same a
      simp [move, holds, Phase.finish] at this
    | _ => rfl
  | finish log s t a f run st before after
    ih =>
    have inv := Reachable.invariant key s (Run.reachable key log s run)
    rw [fits_append, held_append]
    cases st <;> grind [move, Phase.finish, Invariant]

/-- For every interleaving, some world gives each finished attempt the same ending when `once`
runs the attempts one at a time in the order they finished. That world then holds the keys the
interleaving committed. -/
theorem linearizable (key : Attempt → IdempotencyKey) (ss : Attempt → List Statement)
    (log : List (Attempt × Finish)) (s : State Attempt IdempotencyKey) (h : Run key log s) :
    ∃ answers : List Answer,
      ((replay key ss (log.map (·.1)) { clock := 0, answers := answers }).1.map Finish.ofAnswer =
          log.map (·.2)) ∧
        ∀ k,
          k ∈ (replay key ss (log.map (·.1)) { clock := 0, answers := answers }).2.keys ↔
            s.keys k := by
  obtain ⟨fits, keys⟩ := Run.fits key log s h
  obtain ⟨endings, same, _⟩ :=
    replay_script key ss log { clock := 0, answers := script ss log } [] fits (by simp)
  exact
    ⟨script ss log, endings, fun k => by
      rw [same]; exact keys k⟩

end Espal.Interleaving
