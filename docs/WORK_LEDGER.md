# Work ledger

## Scope

The target is the PA equivalence for the pure rank-embedding scheme. The
[statement](../src/Challenge/LaverReflectionChallenge.lean) fixes the exact
formulas. Choice, Wholeness, forcing, other large-cardinal comparisons and
growth bounds are outside this project. Module counts track compilation.
The mathematical obligations below track what remains to prove.

## Verified revisions

Open the [Lean workflow](https://github.com/Rogerhu12/laver-reflection/actions/workflows/lean.yml)
and select the successful **Integration** run for the commit of interest.
The job summary gives its full checkout SHA, module and line counts by package,
and gate outcomes. Download `lean-audit-<sha>-<attempt>` from that run for the
module inventory, audited names, replay log, check results and Markdown ledger.
A branch build alone has no acceptance ledger. A skipped solution comparator
means that the solution file is absent. The [independent statement tests](https://github.com/Rogerhu12/laver-reflection/actions/workflows/statement.yml)
have their own runs.

The [inventory script](../ci/audit.py) counts tracked `LT.lean`, `LTF.lean`
and all Lean sources below both trees, including package audits. Each physical
source line counts once, including the last line without a newline. The root
audit driver and isolated Challenge are outside that count. The [driver](../Audit.lean)
checks the three-axiom allowlist for all safe declarations against the actual
imports. The workflow reconciles the exact module lists after joint import,
declaration audit and kernel replay and requires the fresh entry-point replay.

## Open mathematical units

The [proof map](PROOF_MAP.md) describes the two directions. The
[fixed endpoint](../LTF/Endpoint/Remaining.lean) requires the fields of
`LTF.Endpoint.Remaining`. The [H5 specialization](../LTF/H/FromL1.lean)
uses [L1 obligations](../LTF/L1/Fixed.lean) to supply a subset of them.
A verified build of this conditional result leaves the inputs below open.

* **Reflection implies LT.** [C2](../tasks/next/C.md) needs the segment
  deduction used by [AppliedCut.consume](../LTF/C/AppliedCut.lean), including
  closure of the product and critical-sequence calculations.
  [C3](../tasks/next/Readout.md) needs a checked arithmetic readout in the
  actual translation. The [generator](../LTF/I/Scan.lean) and the
  [truth equation](../LTF/A/TruthEquation.lean) consume the resulting
  `B.UpperInput`. The [U1 link](../LTF/U1/Link.lean) consumes the three
  [sets of sequents](../tasks/next/U1.md) for geometry, orbits and codes.
* **Trial supply.** [D2](../tasks/next/D.md) must supply
  `PA Supply.dataSentence` for arbitrary internal lengths. See [RecoverBlocks](../LTF/D/RecoverBlocks.lean) for the
  block reduction used by the supply argument.
* **Finite conditions and proof lines.** [F2](../tasks/next/F.md) needs
  the live stage sequent and compatible results for successful and
  unsuccessful selections. `Decode.finish` also needs the semantic
  line cases including [earlier references](../tasks/next/References.md), descent for the active scheme instance and a proof
  of the sign of the translated matrix in the selected realization.
  [I3](../tasks/next/I3.md) concerns the ordinary translation. Its
  internal correctness also remains open.
* **Records and adjacent levels.** [E3](../tasks/next/E3.md) needs
  `Domain`, `Forward` and `Reverse` for the restriction. [G3](../tasks/next/CommonRecord.md)
  must use the same query. The [fixed row](../LTF/Endpoint/Rows.lean)
  uses the domain and window sequents. See [L1](../tasks/next/L1.md) for
  the remaining timing, row, inclusion, invariance and top-instance inputs.
* **Independent target.** The period formula agrees by reduction.
  The general [comparison](../LTF/Integration/Compare.lean) still needs the proof
  conversions [into](../tasks/next/FromTape.md) and
  [out of](../tasks/next/B3.md) the implementation. A
  [fixed-instance assembly](../tasks/next/Period.md) could narrow the
  last conversion to the generated period instances.
  The [H5 audit](../LTF/Endpoint/Audit.lean) checks the consumer of the
  two conversions at the exact PA target.
