# F · Recovering the witnesses of one trial

Branch `ltf/f` incorporates main at `817842b` and `54319ed`.
The unconditional PA proof remains open.

## Shared build

* `Schedule.elementary`, `Signs.Diagram.sat_sub`, `Short.induce`,
  `Bounded.transfer`, `Omega.Bottom.returnBlock` and `noFailure`
  give the model argument under their task, transport and row laws.
  The syntax here is external.
* `Internal.Triple.uniform` binds b,a,d independently. `Code.minimum`,
  `Selection.success`, `Stages.every` and `Stages.merge` are PA
  deductions. The last rule allows the whole realization to change
  when the prefix grows. `Paths.all` proves the numeral induction.
* `Spine.suffix` works from two terminating lists and matching
  positions. `Marks.transfer` uses strong induction on codes in an
  arithmetic domain. `Cells.table` tests local transitions at visited
  entries. `Group.test` also checks parameter histories and eligibility.
  Its mask check only requests a visit at the root.

## Joint test

`Joint.lean.in` depends on packages absent from this branch. It targets
A `4d08ff7`, B `d6d64f1`, D `4e31da4`, G `f446665`, I `0500a81`.
The adapter uses A's PA completeness for all models of the shared
calculus. The formula, assignment, and proof are object variables.

* `Joint.supply` uses D's `packTriple`. `Decode.trialFields`
  opens `trial5` at the original (r,i). `cap` uses the strict bound
  from slot 23 to slot 26. The level belongs to that r by injectivity.
* `Decode.oneTrial : PA (Packet.result I.datum observations)`
  is conditional inside PA. Given a trial and a list z with the
  specified observations it produces a hit in that trial. `readSame`
  keeps z. `packetBound` bounds each leading digit separately.
  `packetTail` identifies the parameter suffix. `fromCells` proves
  the matrix from local checks, a root visit and its positive bit.
* `Decode.simultaneous` collects definable cutoffs in the PA model
  before choosing r,u,z. `groupNames`, `groupHistories` and
  `groupCells` specialize the joint group tests. `groupRead` has
  I's `Reading.Read` type under the remaining `Sign` obligation.
* `Decode.finish` is conditional. D still owes `Coordinates`.
  F needs the stage liveness, successful and missed search rules
  from coded conditions using E, and the sign transfer for the
  interpreted block. B and G need the classification and local
  line rules in I's calculus, including descent for one numeral.
  Auxiliary masks are not part of D's trial.

## Verification

The joint checks cover 12 modules including replay at `aa2914c`
and compilation of 15 at `24bdb5c`. The joint audit at the latter
revision reported only `propext`, `Classical.choice` and `Quot.sound`.
[The branch build](https://github.com/Rogerhu12/laver-reflection/actions/runs/49092323506)
at `3501b13` built all 23 F modules on Lean 4.34.1 (44 jobs).
`Marks.transfer` and `Spine.prefixBound` used no axioms.
`Paths.all` used `propext` and `Quot.sound`. Standalone replay was
skipped by the branch workflow. Further changes and the joint test
await verification.

```sh
lake build LTF.F.Short LTF.F.Signs LTF.F.Readback
lake build
lake env lean LTF/F/Check.lean
lake env leanchecker --verbose LT LTF
lake env leanchecker --fresh LTF.F.Check
```

After adding the indicated sibling packages in a separate checkout,
run `lake build LTF.I.Dispatch LTF.A.TruthEquation LTF.A.TruthPA LTF.F.Check`
and `lake env lean --stdin < LTF/F/Joint.lean.in`.
