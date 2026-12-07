module

public import Veil

/-!
The model of `../Interleaving.lean` in Veil. An attempt is one transaction that sends its key's
row and then its writes. `send` merges the plain model's `refuse`, `block` and `hold`.
-/

veil module OnceKey

type attempt
type key
enum phase = {idle, blocked, holding, committed, aborted, repeated}

immutable function keyOf : attempt → key
function at : attempt → phase
relation done : key → Bool

#gen_state

after_init {
  at A := idle
  done K := false
}

action send (a : attempt) {
  require at a = idle ∨ at a = blocked
  if done (keyOf a) then
    at a := repeated
  else
    if ∃ b, at b = holding ∧ keyOf b = keyOf a then
      at a := blocked
    else
      at a := holding
}

action commit (a : attempt) {
  require at a = holding
  at a := committed
  done (keyOf a) := true
}

action abort (a : attempt) {
  require at a = holding
  at a := aborted
}

safety [committed_unique] at A = committed ∧ at B = committed ∧ keyOf A = keyOf B → A = B
invariant [holder_unique] at A = holding ∧ at B = holding ∧ keyOf A = keyOf B → A = B
invariant [repeated_committed] at A = repeated → ∃ b, at b = committed ∧ keyOf b = keyOf A
invariant [key_iff_committed] done K ↔ ∃ a, at a = committed ∧ keyOf a = K
invariant [held_open] at A = holding → ¬ done (keyOf A)

#gen_spec

#model_check { attempt := Fin 3, key := Fin 2 } { keyOf := fun a => if a.val < 2 then 0 else 1 }

#check_invariants

end OnceKey
