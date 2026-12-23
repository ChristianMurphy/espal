/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

/-!
# Writes under one idempotency key, interleaved

`World` runs `once` as one step. This model goes one level down, to transactions that interleave
on Postgres. An attempt is one transaction that sends its key's row and then its writes. A retry
is another attempt with the same key.

`Step` lists what one attempt can do next, and `Reachable` is every state some order of steps
leads to. `committed_unique` shows that no order commits two attempts with one key.

The model assumes that Postgres makes an insert wait while another transaction holds the same
unique key uncommitted. `lake exe postgres-test` steps real transactions through `block`,
`refuse`, `hold`, `commit` and `abort` to check that. `linearizable` in `EspalCore.Linearizable`
ties these steps to `once`. The model makes no claim that an attempt ever finishes.
-/

@[expose] public section

namespace Espal.Interleaving

/-- Where an attempt is. -/
inductive Phase where
  /-- Not started. -/
  | idle
  /-- Waiting for the attempt that holds its key. -/
  | blocked
  /-- Its key's row is written and not yet committed. -/
  | holding
  /-- Its key and its writes took effect. -/
  | committed
  /-- Rolled back, by a refused statement or a lost connection. -/
  | aborted
  /-- Refused because its key was already committed. -/
  | repeated
  deriving DecidableEq, Repr

/-- The phase of every attempt, and the keys that are committed. -/
structure State (Attempt Key : Type) where
  /-- Where each attempt is. -/
  phase : Attempt → Phase
  /-- Whether a key's row is committed. -/
  keys : Key → Prop

variable {Attempt Key : Type} [DecidableEq Attempt]

/-- `phase` with attempt `a` moved to `p`. -/
def move (phase : Attempt → Phase) (a : Attempt) (p : Phase) : Attempt → Phase := fun b =>
  if b = a then p else phase b

/-- The state before any attempt starts. -/
def State.init : State Attempt Key :=
  ⟨fun _ => .idle, fun _ => False⟩

/-- One step of one attempt. `key` gives each attempt's key. An attempt that hasn't written its
key's row sends it, and a blocked one sends it again when it wakes. -/
inductive Step (key : Attempt → Key) : State Attempt Key → State Attempt Key → Prop
  /-- The key is committed, so the insert is refused. -/
  |
  refuse (s : State Attempt Key) (a : Attempt) :
    s.phase a = .idle ∨ s.phase a = .blocked →
      s.keys (key a) → Step key s { s with phase := move s.phase a .repeated }
  /-- Another attempt holds the key, so the insert waits. -/
  |
  block (s : State Attempt Key) (a b : Attempt) :
    s.phase a = .idle ∨ s.phase a = .blocked →
      ¬s.keys (key a) →
      s.phase b = .holding → key b = key a → Step key s { s with phase := move s.phase a .blocked }
  /-- Nobody holds the key, so the insert succeeds. -/
  |
  hold (s : State Attempt Key) (a : Attempt) :
    s.phase a = .idle ∨ s.phase a = .blocked →
      ¬s.keys (key a) →
      (∀ b, s.phase b = .holding → key b ≠ key a) →
      Step key s { s with phase := move s.phase a .holding }
  /-- The attempt commits, so its key and its writes take effect together. -/
  |
  commit (s : State Attempt Key) (a : Attempt) :
    s.phase a = .holding → Step key s ⟨move s.phase a .committed, fun k => k = key a ∨ s.keys k⟩
  /-- The attempt rolls back. -/
  |
  abort (s : State Attempt Key) (a : Attempt) :
    s.phase a = .holding → Step key s { s with phase := move s.phase a .aborted }

/-- The states that some order of steps leads to. -/
inductive Reachable (key : Attempt → Key) : State Attempt Key → Prop
  /-- The state before any attempt starts. -/
  | init : Reachable key State.init
  /-- One more step from a reachable state. -/
  | step (s t : State Attempt Key) : Reachable key s → Step key s t → Reachable key t

/-- What every reachable state satisfies. `open_` says a held key isn't committed, which the
others need to survive a commit. -/
structure Invariant (key : Attempt → Key) (s : State Attempt Key) : Prop where
  /-- At most one attempt holds a key. -/
  holder : ∀ a b, s.phase a = .holding → s.phase b = .holding → key a = key b → a = b
  /-- A held key isn't committed. -/
  open_ : ∀ a, s.phase a = .holding → ¬s.keys (key a)
  /-- A key is committed exactly when an attempt with that key committed. -/
  keys : ∀ k, s.keys k ↔ ∃ a, s.phase a = .committed ∧ key a = k
  /-- A repeat follows a commit of its key. -/
  repeated : ∀ a, s.phase a = .repeated → ∃ b, s.phase b = .committed ∧ key b = key a
  /-- At most one attempt commits a key. -/
  committed : ∀ a b, s.phase a = .committed → s.phase b = .committed → key a = key b → a = b

omit [DecidableEq Attempt] in
theorem Invariant.init (key : Attempt → Key) : Invariant key (State.init : State Attempt Key) := by
  constructor <;> simp [State.init]

theorem Invariant.step (key : Attempt → Key) (s t : State Attempt Key) (h : Invariant key s)
    (st : Step key s t) : Invariant key t := by
  obtain ⟨holder, open_, keys, repeated, committed⟩ := h
  cases st <;> constructor <;> grind [move]

theorem Reachable.invariant (key : Attempt → Key) (s : State Attempt Key) (h : Reachable key s) :
    Invariant key s := by
  induction h with
  | init => exact Invariant.init key
  | step s t _ st ih => exact Invariant.step key s t ih st

/-- No order of steps commits two attempts with one key. -/
theorem committed_unique (key : Attempt → Key) (s : State Attempt Key) (h : Reachable key s)
    (a b : Attempt) (ha : s.phase a = .committed) (hb : s.phase b = .committed)
    (same : key a = key b) : a = b :=
  (Reachable.invariant key s h).committed a b ha hb same

/-- An attempt is refused as a repeat only when an attempt with its key committed. -/
theorem repeated_committed (key : Attempt → Key) (s : State Attempt Key) (h : Reachable key s)
    (a : Attempt) (ha : s.phase a = .repeated) : ∃ b, s.phase b = .committed ∧ key b = key a :=
  (Reachable.invariant key s h).repeated a ha

/-- At most one attempt holds a key uncommitted. -/
theorem holder_unique (key : Attempt → Key) (s : State Attempt Key) (h : Reachable key s)
    (a b : Attempt) (ha : s.phase a = .holding) (hb : s.phase b = .holding) (same : key a = key b) :
    a = b :=
  (Reachable.invariant key s h).holder a b ha hb same

/-- A key is committed exactly when an attempt with that key committed. -/
theorem key_iff_committed (key : Attempt → Key) (s : State Attempt Key) (h : Reachable key s)
    (k : Key) : s.keys k ↔ ∃ a, s.phase a = .committed ∧ key a = k :=
  (Reachable.invariant key s h).keys k

end Espal.Interleaving
