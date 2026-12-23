module

import EspalCore
meta import EspalCore

/-!
Tests for `linearizable`, which ties interleaved attempts to `once`. A concrete run shows that
`Run` isn't empty, and `replay` with the run's script gives the endings its log holds.
-/

open Espal Espal.Interleaving

namespace LinearizableTests

def k : IdempotencyKey :=
  ⟨"orders.place", "a", by decide⟩

def order : Statement :=
  ⟨"insert into orders values ($1)", #["a"]⟩

/-! Three attempts share a key. The first holds it and rolls back, the second commits, and the
third is refused as a repeat. -/

def log : List (Nat × Finish) :=
  [(0, .failed), (1, .fresh), (2, .repeated)]

example : ∃ s : State Nat IdempotencyKey, Run (fun _ => k) log s := by
  have held0 : Run (fun _ : Nat => k) [] _ :=
    .quiet _ _ _ .init (.hold State.init 0 (.inl rfl) (by simp [State.init]) (by simp [State.init]))
      (by grind [move, Phase.finish, State.init])
  have failed0 : Run (fun _ : Nat => k) [(0, .failed)] _ :=
    .finish _ _ _ 0 .failed held0 (.abort _ 0 (by simp [move])) (by simp [move, Phase.finish])
      (by simp [move, Phase.finish])
  have held1 : Run (fun _ : Nat => k) [(0, .failed)] _ :=
    .quiet _ _ _ failed0
      (.hold _ 1 (.inl (by simp [move, State.init])) (by simp [State.init])
        (by grind [move, State.init]))
      (by grind [move, Phase.finish, State.init])
  have fresh1 : Run (fun _ : Nat => k) [(0, .failed), (1, .fresh)] _ :=
    .finish _ _ _ 1 .fresh held1 (.commit _ 1 (by simp [move])) (by simp [move, Phase.finish])
      (by simp [move, Phase.finish])
  exact
    ⟨_,
      .finish _ _ _ 2 .repeated fresh1 (.refuse _ 2 (.inl (by simp [move, State.init])) (by simp))
        (by simp [move, Phase.finish, State.init]) (by simp [move, Phase.finish])⟩

/-! `once`, run for those attempts in order against the log's script, ends each one as the log
says and holds the key once. -/

#guard script (fun _ => [order]) log == [.error .deadlock, .ok #[], .ok #[]]

#guard
  ((replay (fun _ => k) (fun _ => [order]) (log.map (·.1))
          { clock := 0, answers := script (fun _ => [order]) log }).1.map
      Finish.ofAnswer) ==
    log.map (·.2)

#guard
  (replay (fun _ => k) (fun _ => [order]) (log.map (·.1))
        { clock := 0, answers := script (fun _ => [order]) log }).2.keys ==
    [k]

/-! With no answers, the first attempt isn't refused, so it commits and the endings differ. -/

#guard
  ((replay (fun _ => k) (fun _ => [order]) (log.map (·.1)) { clock := 0 }).1.map Finish.ofAnswer) ==
    [.fresh, .repeated, .repeated]

end LinearizableTests
