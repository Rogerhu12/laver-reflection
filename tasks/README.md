# One route to the reflection equivalence

All packages work toward the same PA derivation. The only set theory in
the target is the pure rank-embedding scheme. Choice, forcing, comparisons
with other theories and quantitative growth bounds are outside this scope.

| Package | Branch | Deliverable |
| --- | --- | --- |
| A | `ltf/a` | Instantiate the PA syntax and uniform reflection sentence. Assemble the two internal derivations. |
| B | `ltf/b` | Check coded pure set proofs, translate arithmetic, and generate the proof of each numeral instance from C's fixed derivation. |
| C | `ltf/c` | Derive in ZF the fixed implication from a critical sequence witnessing E(k+2) to the finite table witness for k. |
| D | `ltf/d` | From LT, construct a finite trial of any required positive length admitting zero, including both eligible cells. |
| E | `ltf/e` | Formalize the finite command rules, two-input records, comprehension and restriction graphs. |
| F | `ltf/f` | From arbitrarily long counterexamples, construct the auxiliary structure and recover arithmetic witnesses uniformly in the codes. |
| G | `ltf/g` | Interpret pure ZF and each required embedding instance in adjacent levels of the auxiliary structure. |

## Interfaces

- Import the relevant `LT` modules. Use `Laver.Arith.Form 0` for closed arithmetic sentences and `Laver.Arith.PA` for the outer derivation. The target uses `Laver.Arith.ltSentence`. Keep all additional hypotheses visible.
- Use natural-number codes. The empty list is 0 and a pair of a head $a$ and tail $b$ has code $2^a(2b+1)$. Finite syntax trees pair a constructor tag with a list of children. Record variable order, translations and validity checks explicitly.
- In the upper direction C supplies a fixed derivation to B. A consumes a single PA proof quantifying over all $k$, including nonstandard inputs.
- In the reverse direction D supplies trials. E, F and G supply soundness and witness recovery. A translated existential instance can take an unused universal variable instantiated at zero. The parameters of the original formula still range over all coded assignments.
- Keep the trial's two cells strictly above the base column. A spare initial edge is needed even when the input is zero.

## Submitting a package

Start from `main`, use the assigned branch, and keep files under `LTF/<letter>/`
with namespace `LTF.<letter>`. Lake discovers submodules automatically.
Keep a short `HANDOFF.md` with the exact theorem names, dependencies, test
results and remaining proof obligations. Keep examples and checks reproducible.

Use `lake build`, `#check`, `#print axioms` and kernel replay. A conditional
result should name its assumptions and identify their owners. A theorem is
complete only when its full type matches the target and its dependencies
are discharged. Accepted axioms are `propext`, `Classical.choice` and
`Quot.sound`. Do not commit proof holes, extra axioms or generated binaries.

This repository is public. Publish original formalization work only.
Keep source manuscripts, private links, conversations, credentials and
machine-specific logs out of the repository.
