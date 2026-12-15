# Work ledger

> Historical record from [the original development](../README.md). See the [current proof map](../../PROOF_MAP.md) for the completed results.

## Scope

The target is the PA equivalence for the pure rank-embedding scheme. The
[statement](../../../src/Challenge/LaverReflectionChallenge.lean) fixes the exact
formulas. Choice, Wholeness, forcing, other large-cardinal comparisons and
growth bounds are outside this project. Module counts track compilation.
The dated entries below preserve the obligations at their original revisions.

## Closed library theorem, 15 December 2026

[The verified proof](https://github.com/Rogerhu12/laver-reflection/blob/7bc8ad59a7dfe628f805b7a085be74dc5aafe33f/LTF/TOPQUOT/Proof.lean)
derives `PA (Form.iff LaverReflection.LT LaverReflection.RFN)` with no
arguments. Its [integration run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49493704322)
and [main run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49494235600) used the same
commit, `7bc8ad59a7dfe628f805b7a085be74dc5aafe33f`. The inventory contained 3,781 modules and
465,007 lines. The three dependencies printed for `TOPQUOT.proof` were
`propext`, `Classical.choice` and `Quot.sound`.

The solution was introduced after that library check. See the
[FINAL record](https://github.com/Rogerhu12/laver-reflection/blob/queue/QUEUE.md)
for the solution revision and its independent comparison. The
[proof map](PROOF_MAP.md) follows the derivation used by the solution.

## Verified revisions

Open the [Lean workflow](https://github.com/Rogerhu12/laver-reflection/actions/workflows/lean.yml)
and select the successful **Integration** run for the commit of interest.
The job summary gives its full checkout SHA, module and line counts by package,
and gate outcomes. Download `lean-audit-<sha>-<attempt>` from that run for the
module inventory, audited names, check results and Markdown ledger.
A branch build alone has no acceptance ledger. A skipped solution comparator
means that the solution file is absent. The [independent statement tests](https://github.com/Rogerhu12/laver-reflection/actions/workflows/statement.yml)
have their own runs.

The [inventory script](../../../ci/audit.py) counts tracked `LT.lean`, `LTF.lean`
and all Lean sources below both trees, including package audits. Each physical
source line counts once, including the last line without a newline. The root
audit driver and isolated Challenge are outside that count. The [driver](../../../Audit.lean)
checks the three-axiom allowlist for all safe declarations against the actual
imports. The workflow checks that Git, joint imports and the declaration audit
list exactly the same modules. Kernel replay has been retired for all stages.
Older entries below describe the checks performed at their original revisions.

For current obligations see the [live queue](https://github.com/Rogerhu12/laver-reflection/blob/queue/QUEUE.md).
[JOIN](../../../LTF/JOIN/Audit.lean) uses the guarded source in the geometric tape,
the period and code consumers, and separate tests for H5 and H6. The H5
obstructions below are historical regression results. The original lower
consumer was [H6.Pieces.implementationLower](../../../LTF/H6/SupplyEnd.lean).

## Joint verification on 2026-12-13

[GitHub Actions](https://github.com/Rogerhu12/laver-reflection/actions/runs/49108932794)
checked [`3027436`](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836)
with Lean 4.34.1. **506 / 506 modules** built and passed joint import. The
kernel replay log lists every library module in the checked Git tree
exactly once. A fresh replay of the entry point also passed. The audit
covered 20,678 safe declarations including 12,896 theorems. Its
axiom set was `propext`, `Classical.choice` and `Quot.sound`.

| Package at the checked revision | Compiled / present | Source lines | Unbuilt |
| --- | ---: | ---: | ---: |
| [A](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836/LTF/A) | 79 / 79 | 10,008 | 0 |
| [B](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836/LTF/B) | 67 / 67 | 9,708 | 0 |
| [C](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836/LTF/C) | 90 / 90 | 12,732 | 0 |
| [D](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836/LTF/D) | 74 / 74 | 7,178 | 0 |
| [E](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836/LTF/E) | 56 / 56 | 7,761 | 0 |
| [F](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836/LTF/F) | 32 / 32 | 3,978 | 0 |
| [G](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836/LTF/G) | 33 / 33 | 3,904 | 0 |
| [H](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836/LTF/H) | 22 / 22 | 1,975 | 0 |
| [I](https://github.com/Rogerhu12/laver-reflection/tree/30274364ea9a66dba2fd224adfc2d15904c9e836/LTF/I) | 29 / 29 | 3,205 | 0 |
| Total | **482 / 482** | **60,449** | **0** |

The 6 [integration modules](../../../LTF/Integration) add 3,316 lines. The
16 shared `LT` files and the two library roots add 2,381 lines. The joint
tree contains 66,146 lines. The isolated Challenge and the audit driver
are excluded.

This check built the project on a new branch without a prior build cache.

## Results at that revision

* [H4](../../../LTF/H/ReadTruth.lean) proves the correspondence of the two
  truth predicates for the original well-formed block and assignment.
  The [first direction](../../../LTF/H/WriteTruth.lean) writes the independent
  trace. The reverse direction recovers the evaluation from the trace.
  The [audit](../../../Audit.lean) applies both sequents along with formation
  and substitution. The two `Recode` arguments are still required.

## Earlier inputs retained in the joint check

* [A3](../../../LTF/A/DirectBridge.lean) supplies formation and substitution
  from the implementation to the independent syntax. The same closed
  instance is used in both. The [audit](../../../Audit.lean) applies the
  [other direction](../../../LTF/H/Substitution.lean) to
  `A.Direct.target_iff_of_remaining`.
* [E2](../../../LTF/E/Make.lean) fixes a restriction record. Its `make`,
  `time` and `decision` are PA sequents. The comparison in `standard`
  uses the standard numbers. See [E3](../tasks/next/E3.md) for its
  remaining PA sequents.
* Separate checks for [A3](https://github.com/Rogerhu12/laver-reflection/actions/runs/49105761779)
  and [E2](https://github.com/Rogerhu12/laver-reflection/actions/runs/49105971895)
  also passed. The library uses the default heartbeat limit throughout.
* [D](../../../LTF/D/Extension.lean) uses LT to extend all
  first-row actions at an old level to one common higher table.
  The [midpoint criterion](../../../LTF/D/HalfTable.lean) and [last step](../../../LTF/D/LastStep.lean)
  are PA theorems. [EdgeSupply](../../../LTF/D/EdgeSupply.lean) reduces the
  remaining data to an explicit sentence about edges.
* [F](../../../LTF/Integration/Readback.lean) now proves the grouped histories,
  name bounds and local matrix checks. The corrected `collectAt` supports
  the stage argument. The audit plugs [B.classify](../../../LTF/B/Classify.lean)
  into `Decode.finish` and `I.assembleAll`.
* [C](../../../LTF/C/Witness.lean) verifies the transfer of quantified witnesses
  for internal matrix codes. [RankCut](../../../LTF/C/RankCut.lean) derives
  a hierarchy of restrictions. Both use the actual pure ZF verifier.

## Mathematical units open at that revision

See the [proof map](PROOF_MAP.md) for the argument order, the two directions
and the correspondence between the general and grouped formulations.

* **Reflection implies LT.** [C2](../tasks/next/C.md) needs the segment
  deduction used by [AppliedCut.consume](../../../LTF/C/AppliedCut.lean), including
  closure of the product and critical-sequence calculations.
  [C3](../tasks/next/Readout.md) needs a checked arithmetic readout in the
  actual translation. The [generator](../../../LTF/I/Scan.lean) and the
  [truth equation](../../../LTF/A/TruthEquation.lean) consume the resulting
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
  line cases including [earlier references](../tasks/next/References.md), descent for the active scheme instance and a proof
  of the sign of the translated matrix in the selected realization.
  [I3](../tasks/next/I3.md) concerns the ordinary translation. Its
  internal correctness also remains open.
* **Records and adjacent levels.** [E3](../tasks/next/E3.md) needs
  `Domain`, `Forward` and `Reverse` for the restriction. [G3](../tasks/next/CommonRecord.md)
  must use the same query. The [unit-row proof](../../../LTF/G/CodedUnit.lean)
  uses a specialized test. Trimming, well-foundedness, inclusion,
  invariance and the high-level instance must hold for the chosen levels.
* **Independent target.** The period formula agrees by reduction.
  The general [comparison](../../../LTF/Integration/Compare.lean) still needs the proof
  conversions [into](../tasks/next/FromTape.md) and
  [out of](../tasks/next/B3.md) the implementation. A
  [fixed-instance assembly](../tasks/next/Period.md) could narrow the
  last conversion to the generated period instances.
  [H5](../tasks/next/H5.md) asks for a checked application of the
  grouped lower argument and the record sequents to this target.

## Independent testing and earlier results

The [Challenge](../../../src/Challenge/LaverReflectionChallenge.lean) is isolated
from the proof library. The [comparator controls](https://github.com/Rogerhu12/laver-reflection/actions/runs/49097621969)
accepted a matching control and rejected a weakened implication and a changed
RFN definition. Real solution comparison is skipped until a solution exists.

Earlier default-branch runs checked [351 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49097621438),
[371 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49101253236),
[411 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49104487915),
[469 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49107276108)
and [494 modules](https://github.com/Rogerhu12/laver-reflection/actions/runs/49108511084).
