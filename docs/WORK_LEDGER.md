# Work ledger

## Scope

The target is the PA equivalence for the pure rank-embedding scheme. The
[statement](../src/Challenge/LaverReflectionChallenge.lean) fixes the exact
formulas. Choice, Wholeness, forcing, other large-cardinal comparisons and
growth bounds are outside this project. Module counts track compilation.
The mathematical obligations below track what remains to prove.

## Joint verification on 2026-12-13

[GitHub Actions](https://github.com/Rogerhu12/laver-reflection/actions/runs/49104950810)
checked [`542bbcb`](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1)
with Lean 4.34.1. **469 / 469 modules** built and passed joint import. The
kernel replay log lists every library module in the checked Git tree
exactly once. A fresh replay of the entry point also passed. The audit
covered 19,907 safe declarations including 12,296 theorems. Its
axiom set was `propext`, `Classical.choice` and `Quot.sound`.

| Package at the checked revision | Compiled / present | Source lines | Unbuilt |
| --- | ---: | ---: | ---: |
| [A](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1/LTF/A) | 72 / 72 | 9,207 | 0 |
| [B](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1/LTF/B) | 67 / 67 | 9,708 | 0 |
| [C](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1/LTF/C) | 90 / 90 | 12,732 | 0 |
| [D](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1/LTF/D) | 74 / 74 | 7,178 | 0 |
| [E](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1/LTF/E) | 38 / 38 | 5,995 | 0 |
| [F](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1/LTF/F) | 32 / 32 | 3,978 | 0 |
| [G](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1/LTF/G) | 33 / 33 | 3,904 | 0 |
| [H](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1/LTF/H) | 10 / 10 | 851 | 0 |
| [I](https://github.com/Rogerhu12/laver-reflection/tree/542bbcbe06d2aa9c52da9894462d143c81fa5ce1/LTF/I) | 29 / 29 | 3,205 | 0 |
| Total | **445 / 445** | **56,758** | **0** |

The 6 [integration modules](../LTF/Integration) add 3,316 lines. The
16 shared `LT` files and the two library roots add 2,381 lines. The joint
tree contains 62,455 lines. The isolated Challenge and the audit driver
are excluded.

## Results in this revision

* [H3](../LTF/H/Substitution.lean) gives the exact same closed instance
  to the implementation after an independent substitution succeeds.
  The [audit](../Audit.lean) applies both H proofs to `Direct.target_iff`.
* [D](../LTF/D/Extension.lean) uses LT to extend all
  first-row actions at an old level to one common higher table.
  The [midpoint criterion](../LTF/D/HalfTable.lean) and [last step](../LTF/D/LastStep.lean)
  are PA theorems. [EdgeSupply](../LTF/D/EdgeSupply.lean) reduces the
  remaining data to an explicit sentence about edges.
* [F](../LTF/Integration/Readback.lean) now proves the grouped histories,
  name bounds and local matrix checks. The corrected `collectAt` supports
  the stage argument. The audit plugs [B.classify](../LTF/B/Classify.lean)
  into `Decode.finish` and `I.assembleAll`.
* [C](../LTF/C/Witness.lean) verifies the transfer of quantified witnesses
  for internal matrix codes. [RankCut](../LTF/C/RankCut.lean) derives
  a hierarchy of restrictions. Both use the actual pure ZF verifier.
* The library now uses the default heartbeat limit throughout. A separate
  [check on the earlier 371 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49102703865)
  removed the 26 earlier overrides before this combined test.

## Open mathematical units

See the [proof map](PROOF_MAP.md) for the argument order, the two directions
and the correspondence between the general and grouped formulations.

* **Reflection implies LT.** [C2](../tasks/next/C.md) needs the segment
  deduction used by [AppliedCut.consume](../LTF/C/AppliedCut.lean), including
  closure of the product and critical-sequence calculations.
  [C3](../tasks/next/Readout.md) needs a checked arithmetic readout in the
  actual translation. The [generator](../LTF/I/Scan.lean) and the
  [truth equation](../LTF/A/TruthEquation.lean) consume the resulting
  `B.UpperInput`.
* **Trial supply.** [D2](../tasks/next/D.md) must supply
  `PA Supply.dataSentence` for arbitrary internal lengths. The
  [separate test](https://github.com/Rogerhu12/laver-reflection/actions/runs/49101857413)
  found five substitution mismatches in `Allocate`. That file, its
  downstream `RecoverBlocks` and the proposed change to the D test
  driver are outside this batch.
* **Finite conditions and proof lines.** [F2](../tasks/next/F.md) needs
  the live stage sequent and compatible results for successful and
  unsuccessful selections. `Decode.finish` also needs the semantic
  line cases, descent for the active scheme instance and a proof
  of the sign of the translated matrix in the selected realization.
  [I3](../tasks/next/I3.md) concerns the ordinary translation. Its
  internal correctness also remains open.
* **Records and adjacent levels.** [E2](../tasks/next/E.md) and
  [G3](../tasks/next/CommonRecord.md) require the same query and the
  same record. The specialized [unit-row proof](../LTF/G/CodedUnit.lean)
  does not give all the premises of `Reading.topOfRecord`. Trimming,
  well-foundedness, inclusion, invariance and the high-level instance
  must hold for the chosen levels.
* **Independent target.** The period formula agrees by reduction. Six
  inputs of [target_iff](../LTF/Integration/Compare.lean) remain open
  in this revision. They are [reverse formation and substitution](../tasks/next/A3.md),
  [both truth readings](../tasks/next/H4.md) and the proof conversions
  [into](../tasks/next/FromTape.md) and [out of](../tasks/next/B3.md)
  the implementation. A [fixed-instance assembly](../tasks/next/Period.md)
  could narrow the second conversion to the generated period instances.

## Independent testing and earlier results

The [Challenge](../src/Challenge/LaverReflectionChallenge.lean) is isolated
from the proof library. The [comparator controls](https://github.com/Rogerhu12/laver-reflection/actions/runs/49097621969)
accepted a matching control and rejected a weakened implication and a changed
RFN definition. Real solution comparison is skipped until a solution exists.

Earlier default-branch runs checked [351 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49097621438),
[371 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49101253236)
and [411 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49104487915).
The last run restored 2,597 files from its predecessor.
