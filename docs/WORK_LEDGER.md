# Work ledger

## Scope

The target is the PA equivalence for the pure rank-embedding scheme. The
[statement](../src/Challenge/LaverReflectionChallenge.lean) fixes the exact
formulas. Choice, Wholeness, forcing, other large-cardinal comparisons and
growth bounds are outside this project. Module counts track compilation.
The mathematical obligations below track what remains to prove.

## Joint verification on 2026-12-13

[GitHub Actions](https://github.com/Rogerhu12/laver-reflection/actions/runs/49100081611)
checked [`417191b`](https://github.com/Rogerhu12/laver-reflection/tree/417191b84fcf070886f39f947afe6ff6d1d08196)
with Lean 4.34.1. **371 / 371 modules** built, imported together and passed
kernel replay. The fresh replay of the entry point passed as well. The
audit covered 17,252 safe declarations including 10,442 theorems. Its
axiom set was `propext`, `Classical.choice` and `Quot.sound`.

| Package at the checked revision | Compiled / present | Source lines | Unbuilt |
| --- | ---: | ---: | ---: |
| [A](https://github.com/Rogerhu12/laver-reflection/tree/417191b84fcf070886f39f947afe6ff6d1d08196/LTF/A) | 72 / 72 | 9,214 | 0 |
| [B](https://github.com/Rogerhu12/laver-reflection/tree/417191b84fcf070886f39f947afe6ff6d1d08196/LTF/B) | 62 / 62 | 8,915 | 0 |
| [C](https://github.com/Rogerhu12/laver-reflection/tree/417191b84fcf070886f39f947afe6ff6d1d08196/LTF/C) | 68 / 68 | 9,914 | 0 |
| [D](https://github.com/Rogerhu12/laver-reflection/tree/417191b84fcf070886f39f947afe6ff6d1d08196/LTF/D) | 28 / 28 | 3,027 | 0 |
| [E](https://github.com/Rogerhu12/laver-reflection/tree/417191b84fcf070886f39f947afe6ff6d1d08196/LTF/E) | 38 / 38 | 5,995 | 0 |
| [F](https://github.com/Rogerhu12/laver-reflection/tree/417191b84fcf070886f39f947afe6ff6d1d08196/LTF/F) | 27 / 27 | 3,523 | 0 |
| [G](https://github.com/Rogerhu12/laver-reflection/tree/417191b84fcf070886f39f947afe6ff6d1d08196/LTF/G) | 23 / 23 | 2,646 | 0 |
| [I](https://github.com/Rogerhu12/laver-reflection/tree/417191b84fcf070886f39f947afe6ff6d1d08196/LTF/I) | 29 / 29 | 3,209 | 0 |
| Total | **347 / 347** | **46,443** | **0** |

The six [integration modules](../LTF/Integration) add 2,439 lines. The
16 shared `LT` files and the two library roots add 2,381 lines. The joint
tree contains 51,263 lines. The isolated Challenge and the audit driver
are excluded.

## Results in this revision

* [A2](../LTF/A/InstanceTotal.lean) proves `PA TotalInstances` and
  `PA UniqueInstances`. Both inputs range over arbitrary internal block
  and assignment codes. The output has no free slots. The proof uses
  completeness for the project calculus after establishing the result
  in every PA model.
* [C](../LTF/C/FixedStages.lean) checks the two rank-stage deductions,
  pair closure and strict motion under the stated tests. It supplies
  `Direct.withStages` with exactly two checked ZF sequents as inputs.
* [I2](../LTF/I/Range.lean) proves totality of the ordinary translation
  on well-formed closed blocks in the standard numbers. Every output
  decodes to a closed formula of B. This conclusion is syntactic.

## Open mathematical units

* **Reflection implies LT.** The [truth equation](../LTF/A/TruthEquation.lean)
  is proved. The [generator](../LTF/Integration/Generate.lean) needs a
  specific pure ZF proof tape `B.UpperInput`. To construct it, [C2](../tasks/next/C.md)
  must supply the geometric sequent. The stage reduction leaves
  `Checked Direct.prepared`, including restricted graphs, their common
  multiplication and the critical sequence. [C3](../tasks/next/Readout.md)
  must supply `Checked Direct.readout` using the actual arithmetic graphs.
* **LT implies reflection.** [D2](../tasks/next/D.md) requires a PA proof
  of `dataSentence` for arbitrary internal lengths. The [readback argument](../LTF/Integration/Readback.lean)
  still needs an actual trial construction, extension, histories,
  eligibility and the root and step proofs. The [expanded assembly](../LTF/I/Integration.lean)
  gives the alternative list of premises for the same implication.
  These include classification of the checked proof, its logical and
  ZF rows, record qualification, adjacent levels, descent at the active
  numeral, inference rules and arithmetic readback in one trial.
* **Translation and statement agreement.** [I3](../tasks/next/I3.md) needs
  the semantic correctness of the ordinary translation. Its application
  to arbitrary internal codes also remains open. The first-return LT
  formulas agree by reduction. The two reflection encodings still require
  formation, substitution, proof recoding and truth comparison in each
  direction. All eight inputs to [`Direct.target_iff`](../LTF/Integration/Compare.lean)
  remain open in this revision. [A3](../tasks/next/A3.md) and
  [H2](../tasks/next/H.md) cover the first conversions.

## Checks outside this revision

The [independent statement](../src/Challenge/LaverReflectionChallenge.lean)
has 612 lines and imports only Init. Its single open theorem is outside
the proof library. The [comparator test](https://github.com/Rogerhu12/laver-reflection/actions/runs/49097621969)
rejected a weakened implication and an altered RFN definition and accepted
a matching control case. The real solution comparison is skipped until a
solution exists.

The [F adapter](../LTF/Integration/Readback.lean) retains the verified
[earlier implementation](https://github.com/Rogerhu12/laver-reflection/blob/3501b1335dc94bf39bf8cd2cf043aab2e048fae3/LTF/F/Joint.lean.in).
The later optional template at `59b0846` left an unresolved definability
goal in `collectAt`. Its proposed `Decode.finish` is outside this batch.
The [D extension check](https://github.com/Rogerhu12/laver-reflection/actions/runs/49100723684)
is also separate.

Earlier joint checks cover [336 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49094877718)
and [351 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49097621438).
The [initial cache check](https://github.com/Rogerhu12/laver-reflection/actions/runs/49091329143)
restored 119 files and rebuilt only the LTF root.
