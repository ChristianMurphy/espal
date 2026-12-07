# Interleaved writes under one idempotency key

`World` runs `once` as one step, which assumes how concurrent transactions behave. This
exploration models the level below in two ways and compares them. An attempt is one transaction
that sends its key's row and then its writes, and a retry is another attempt with the same key.

Both models assume that Postgres makes an insert wait while another transaction holds the same
unique key uncommitted. Neither is tested against Postgres yet.

## Plain Lean

`Interleaving.lean` defines the steps as an inductive relation and proves four statements for
every reachable state, for any number of attempts and keys. `committed_unique` is the headline: no
order of steps commits two attempts with one key. `Statements.lean` pins it and the axioms.

Run `lake build` in this directory. It needs no dependency and uses Espal's toolchain.

## Veil

`veil/OnceKey.lean` is the same model in [Veil](https://github.com/verse-lab/veil). Veil pins
Lean 4.35.0, so the files run inside a Veil checkout and not in Espal's build. Copy them into
`Examples/` there and run `lake lean` on each. These results are from Veil at `b1128cc`.

- `OnceKey.lean` explores 80 states for three attempts and two keys, and proves the same
  invariants for any number, with the solver's proofs checked by Lean.
- `OnceKeyLive.lean` checks a liveness property on that instance. With weak fairness of `send` and
  `commit`, every attempt ends as committed, aborted or repeated. Without fairness it fails, and
  Veil shows the run where an attempt holds its key forever.
- `OnceKeyBroken.lean` removes the wait. Veil shows the two sends that leave two holders.

## How they compare

| | Plain Lean | Veil |
| --- | --- | --- |
| Model, statements and proofs | 140 lines | 63 lines |
| Proof of the inductive step | one `grind` call | automatic |
| A wrong model | the proof fails, with no trace | a trace of the steps |
| Liveness | not attempted | checked on a finite instance |
| Dependencies | none | Veil, cvc5, an older toolchain |
| First build | seconds | about 8 minutes here |
| Ties to Espal's definitions | can import them | separate project today |

Plain Lean suits statements that Espal cites, since they build with the library and name its own
definitions. Veil suits finding the model and its invariant, since a wrong guess costs seconds and
comes with a trace. Its liveness check covers one finite instance, not every size.
