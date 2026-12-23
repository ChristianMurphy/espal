/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Effect

/-!
# Writes that run once per key

`once key ss` sends the statements `ss` so that they take effect only when `key` wasn't used
before. A client that retries a request with the same key therefore writes once.

A `World` records the keys that took effect, and refuses a key it already holds. `keys_nodup`
shows that no run of any program commits one key twice. `once_fresh`, `once_repeated` and
`once_error` say what one `once` does to the world.

These theorems describe the `World` that tests and proofs run against. On Postgres the key is a
row under a unique constraint, sent before `ss` in one transaction. `Once.ofBatch` reads the
answer, and `lake exe postgres-test` checks two requests that race on one key. `Espal.Interleaving`
models the transactions that interleave on that row.
-/

@[expose] public section

namespace Espal

open LeanLinq

/-- What `once` does against a world. A key the world holds is a repeat that changes nothing. A
new key runs its own statement and then `ss` as one batch, and is recorded only when the batch is
accepted. The key's statement takes the first answer, so the world can refuse it. -/
@[simp]
theorem Eff.eval_once (key : IdempotencyKey) (ss : List Statement) (world : World) :
    (once key ss).eval world =
      (if world.keys.contains key then .ok .repeated
        else (batch (key.statement :: ss) world.answers).1.map (.fresh ·.tail),
        { world with
          answers :=
            if world.keys.contains key then world.answers
            else (batch (key.statement :: ss) world.answers).2
          sent := world.sent ++ key.statement :: ss
          written := world.written ++ key.statement :: ss
          committed :=
            if !world.keys.contains key && (batch (key.statement :: ss) world.answers).1.isOk then
              world.committed ++ key.statement :: ss
            else world.committed
          keys :=
            if !world.keys.contains key && (batch (key.statement :: ss) world.answers).1.isOk then
              world.keys ++ [key]
            else world.keys }) :=
  rfl

/-- A key that was used before gives a repeat, and nothing takes effect. -/
theorem once_repeated (key : IdempotencyKey) (ss : List Statement) (world : World)
    (h : key ∈ world.keys) :
    ((once key ss).eval world).1 = .ok .repeated ∧
      ((once key ss).eval world).2.committed = world.committed ∧
      ((once key ss).eval world).2.keys = world.keys := by
  simp [h]

/-- A fresh write had a new key. Its statements and the key's own took effect, and the key is
recorded. -/
theorem once_fresh (key : IdempotencyKey) (ss : List Statement) (world : World) (rows : List Rows)
    (h : ((once key ss).eval world).1 = .ok (.fresh rows)) :
    key ∉ world.keys ∧
      rows.length = ss.length ∧
      ((once key ss).eval world).2.committed = world.committed ++ key.statement :: ss ∧
      ((once key ss).eval world).2.keys = world.keys ++ [key] := by
  by_cases hk : key ∈ world.keys
  · simp [hk] at h
  · cases hb : (batch (key.statement :: ss) world.answers).1 with
    | error e => simp [hk, hb, Except.map] at h
    | ok got =>
      have hrows : got.tail = rows := by simpa [hk, hb, Except.map] using h
      have hlen := batch_length (key.statement :: ss) world.answers got hb
      exact
        ⟨hk, by simp [← hrows, hlen], by simp [hk, hb, Except.isOk, Except.toBool], by
          simp [hk, hb, Except.isOk, Except.toBool]⟩

/-- A refused write takes no effect and records no key, so the client may try again. -/
theorem once_error (key : IdempotencyKey) (ss : List Statement) (world : World) (e : DbError)
    (h : ((once key ss).eval world).1 = .error e) :
    ((once key ss).eval world).2.committed = world.committed ∧
      ((once key ss).eval world).2.keys = world.keys := by
  by_cases hk : key ∈ world.keys
  · simp [hk] at h
  · cases hb : (batch (key.statement :: ss) world.answers).1 with
    | error _ => simp [hb, Except.isOk, Except.toBool]
    | ok got => simp [hk, hb, Except.map] at h

/-- A run of a program with any index records no key twice, from a world that holds none
twice. -/
theorem run_keys_nodup :
    {α : Type} →
      {w : Wp α} →
      (x : FreerD Op opWp α w) → (world : World) → world.keys.Nodup → (run x world).2.keys.Nodup
  | _, _, .pure _, _, h => h
  | _, _, .bindE e f, world, h => by
    have step :
      run (FreerD.bindE e f) world = run (f (Op.answer e world).1) (Op.answer e world).2 := rfl
    rw [step]
    refine run_keys_nodup (f (Op.answer e world).1) (Op.answer e world).2 ?_
    cases e <;> simp only [Op.answer] <;> try exact h
    split
    · next hk =>
        rename_i key _ _
        have hnew : key ∉ world.keys := by simpa using ((Bool.and_eq_true _ _).mp hk).1
        refine List.nodup_append.mpr ⟨h, by simp, fun a ha b hb hab => ?_⟩
        exact hnew (List.mem_singleton.mp (hab ▸ hb) ▸ ha)
    · exact h
  | _, _, .weaken _ x, world, h => run_keys_nodup x world h

/-- No run of `x` commits one key twice, from a world that holds none twice. -/
theorem keys_nodup {α : Type} {x : Eff α} (world : World) (h : world.keys.Nodup) :
    (x.eval world).2.keys.Nodup :=
  run_keys_nodup x world h

end Espal
