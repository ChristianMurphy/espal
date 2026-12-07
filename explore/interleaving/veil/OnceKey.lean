module

public import Veil

/-!
The model of `../Interleaving.lean` in Veil. An attempt is one transaction that sends its key's
row and then its writes. `send` merges the plain model's `refuse`, `block` and `hold`.
-/

set_option veil.smt.trust false

veil module OnceKey

type attempt
type key
enum phase = {idle, blocked, holding, committed, aborted, repeated}

immutable function keyOf : attempt → key
function stage : attempt → phase
relation done : key → Bool

#gen_state

after_init {
  stage A := idle
  done K := false
}

action send (a : attempt) {
  require stage a = idle ∨ stage a = blocked
  if done (keyOf a) then
    stage a := repeated
  else
    if ∃ b, stage b = holding ∧ keyOf b = keyOf a then
      stage a := blocked
    else
      stage a := holding
}

action commit (a : attempt) {
  require stage a = holding
  stage a := committed
  done (keyOf a) := true
}

action abort (a : attempt) {
  require stage a = holding
  stage a := aborted
}

safety [committed_unique] stage A = committed ∧ stage B = committed ∧ keyOf A = keyOf B → A = B
invariant [holder_unique] stage A = holding ∧ stage B = holding ∧ keyOf A = keyOf B → A = B
invariant [repeated_committed] stage A = repeated → ∃ b, stage b = committed ∧ keyOf b = keyOf A
invariant [key_iff_committed] done K ↔ ∃ a, stage a = committed ∧ keyOf a = K
invariant [held_open] stage A = holding → ¬ done (keyOf A)

#gen_spec

#model_check { attempt := Fin 3, key := Fin 2 } { keyOf := fun a => if a.val < 2 then 0 else 1 }

#check_invariants

end OnceKey
