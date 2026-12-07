module

import Interleaving

/-!
Pins the statements and axioms of the interleaving model's theorems, so a changed statement or a
new axiom fails the build.
-/

open Interleaving

/--
info: Interleaving.committed_unique {Attempt Key : Type} [DecidableEq Attempt] (key : Attempt → Key) (s : State Attempt Key)
  (h : Reachable key s) (a b : Attempt) (ha : s.phase a = Phase.committed) (hb : s.phase b = Phase.committed)
  (same : key a = key b) : a = b
-/
#guard_msgs in
#check committed_unique

/-- info: 'Interleaving.committed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms committed_unique

/-- info: 'Interleaving.repeated_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repeated_committed

/-- info: 'Interleaving.holder_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms holder_unique

/-- info: 'Interleaving.key_iff_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms key_iff_committed

/-- The model isn't empty. Two attempts share a key, the first commits, and the second is then
refused as a repeat. -/
example :
    ∃ s : State Bool Unit,
      Reachable (fun _ => ()) s ∧ s.phase true = .committed ∧ s.phase false = .repeated := by
  have held : Reachable (fun _ : Bool => ()) _ :=
    .step _ _ .init (.hold State.init true (.inl rfl) (by simp [State.init]) (by simp [State.init]))
  have done : Reachable (fun _ : Bool => ()) _ := .step _ _ held (.commit _ true (by simp [move]))
  have refused : Reachable (fun _ : Bool => ()) _ :=
    .step _ _ done (.refuse _ false (.inl (by simp [move, State.init])) (by simp))
  exact ⟨_, refused, by simp [move], by simp [move]⟩
