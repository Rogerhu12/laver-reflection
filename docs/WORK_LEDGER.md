# Work ledger

## Scope

The target is the PA equivalence for the pure rank-embedding scheme. The
[statement](../src/Challenge/LaverReflectionChallenge.lean) fixes the exact
formulas. Choice, Wholeness, forcing, other large-cardinal comparisons and
growth bounds are outside this project. Module counts track compilation.
The mathematical obligations below track what remains to prove.

## Joint verification on 2026-12-13

[GitHub Actions](https://github.com/Rogerhu12/laver-reflection/actions/runs/49102487785)
checked [`011bc18`](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb)
with Lean 4.34.1. **411 / 411 modules** built and passed joint import. The
kernel replay log lists every library module in the checked Git tree
exactly once. A fresh replay of the entry point also passed. The audit
covered 18,696 safe declarations including 11,436 theorems. Its
axiom set was `propext`, `Classical.choice` and `Quot.sound`.

| Package at the checked revision | Compiled / present | Source lines | Unbuilt |
| --- | ---: | ---: | ---: |
| [A](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb/LTF/A) | 72 / 72 | 9,214 | 0 |
| [B](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb/LTF/B) | 67 / 67 | 9,708 | 0 |
| [C](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb/LTF/C) | 86 / 86 | 12,225 | 0 |
| [D](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb/LTF/D) | 28 / 28 | 3,027 | 0 |
| [E](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb/LTF/E) | 38 / 38 | 5,995 | 0 |
| [F](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb/LTF/F) | 27 / 27 | 3,523 | 0 |
| [G](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb/LTF/G) | 33 / 33 | 3,904 | 0 |
| [H](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb/LTF/H) | 7 / 7 | 623 | 0 |
| [I](https://github.com/Rogerhu12/laver-reflection/tree/011bc18e181df95331c88125e4ef886792e561eb/LTF/I) | 29 / 29 | 3,209 | 0 |
| Total | **387 / 387** | **51,428** | **0** |

The 6 [integration modules](../LTF/Integration) add 2,439 lines. The
16 shared `LT` files and the two library roots add 2,381 lines. The joint
tree contains 56,248 lines. The isolated Challenge and the audit driver
are excluded.

## Results in this revision

* [B2](../LTF/B/Classify.lean) supplies `B.classify` of the exact type
  `I.Lines.Classify`. It classifies the head of any internal checked
  proof as a logical axiom, a ZF axiom, a scheme instance, modus ponens
  or generalization. The sequent has empty context.
* [C2](../LTF/C/AppliedCut.lean) supplies checked pure ZF deductions
  for two restrictions and their transfer. `AppliedCut.consume` still
  takes a deduction of `Direct.segmentGoal` in the displayed context
  and a checked arithmetic readout.
* [G2](../LTF/G/CodedUnit.lean) derives `Unit` in the qualified context
  of the specialized true-test query. It also supplies `Domain`,
  `Decision` and `Reverse` for that query. The call to `topOfRecord`
  exposes the remaining obligations in `Coded.top`.
* [H2](../LTF/H/Formation.lean) proves `Formation independent implementation`.
  The [audit](../Audit.lean) applies it as the first argument of
  `Direct.target_iff` and checks the type of `B.classify`.
* The [previous batch](https://github.com/Rogerhu12/laver-reflection/actions/runs/49101253236)
  includes [A2](../LTF/A/InstanceTotal.lean), which proves existence,
  closure and uniqueness of instances in PA. [I2](../LTF/I/Range.lean)
  verifies totality and closure of the ordinary translation in the
  standard numbers.

## Open mathematical units

* **Reflection implies LT.** The [truth equation](../LTF/A/TruthEquation.lean)
  and [generator](../LTF/Integration/Generate.lean) leave a fixed ZF proof
  tape `B.UpperInput`. Its [geometric part](../tasks/next/C.md) still
  needs the segment deduction, including the common multiplication and
  critical sequence. Its [arithmetic readout](../tasks/next/Readout.md)
  needs the actual translation graphs.
* **LT implies reflection.** [D2](../tasks/next/D.md) needs an internal
  proof of `dataSentence` for every length. The [readback](../LTF/Integration/Readback.lean)
  requires trial extension, histories, eligibility and the root and step
  proofs. In the [expanded argument](../LTF/I/Integration.lean), proof
  classification leaves the semantic cases for axioms and inference
  rules, the active scheme index and descent, and arithmetic readback.
  [E2](../tasks/next/E.md) and [G2](../tasks/next/G.md) must use a common
  record. `Make`, `Time` and `Forward` for G's specific query remain open
  along with trimming, well-foundedness, inclusion, invariance and the
  top-level instance. Each term must use the same trial and levels.
* **Translation.** [I3](../tasks/next/I3.md) needs the semantic correctness
  of ordinary translation. Its use on arbitrary internal codes remains open.
* **Statement agreement.** The LT formulas agree by reduction. Seven of
  the eight comparison proofs for [reflection](../LTF/Integration/Compare.lean)
  remain open. These are [substitution from the independent checker](../tasks/next/H3.md),
  [formation and substitution in the opposite direction](../tasks/next/A3.md),
  [proof recoding from the implementation](../tasks/next/B3.md), the
  converse proof recoding and [both truth comparisons](../tasks/next/H4.md).
  In particular, the [implementation](../LTF/I/Upper.lean) singles out
  a packed instance for the period formula. Its
  [semantic substitution law](../LTF/B/Translate.lean) alone does not
  provide an internal recoding of either proof tape.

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
The revised
[D trial](https://github.com/Rogerhu12/laver-reflection/actions/runs/49101857413)
and [F readback](https://github.com/Rogerhu12/laver-reflection/actions/runs/49102080319)
checks are separate from this revision.

Earlier joint checks cover [336 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49094877718)
and [351 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49097621438).
The [initial cache check](https://github.com/Rogerhu12/laver-reflection/actions/runs/49091329143)
restored 119 files and rebuilt only the LTF root.
