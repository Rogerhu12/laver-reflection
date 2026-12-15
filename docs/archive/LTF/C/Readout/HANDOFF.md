# C3 arithmetic readout

> Historical record from [the original development](../../../README.md). See the [current proof map](../../../../PROOF_MAP.md) for the completed results.

The branch starts at U1 `7bc3d0b`. It includes the Readout modules shared
by `ltf/c3-next` and main. The eleven-file increment in `82d4440` needed
a bound generator representative and two explicit equality substitutions.
The sole edit to the earlier modules makes `First.trans` public.
[The integration run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49150176342)
on `5a0c941` replayed all 580 modules and audited the 36 Readout modules
imported by `Audit`. The follow-up aligns D09 with the additional UD1
interface and checks the empty scheme-use lists.

## Entry points

Import `LTF.C.Readout.Consumer`. The names below are under
`LTF.C.Hilbert.Readout`. Every `Tape.Arrow p q` is a checked pure ZF
tape for the literal implication. Each producer may supply its tape
independently.

* `Assembly.indexTape` proves `sized → indexed` without any proof
  arguments. It discharges D01–D04. `Consumer.fill` inserts these same
  four trees into U1's original `CodeInputs`.
* `Assembly.readout` consumes `Tape.PeriodTapes` (P01–P09) and
  `Assembly.Remaining decode` (D05–D15). `Tape.ofOrbitInputs` and
  `Consumer.remaining` accept the corresponding tree producers.
  For D09, `Reverse.tape` derives the reverse implication from digit
  functionality at the same row, column and code, using totality and
  forward encoding. `Assembly.digitsOfFunctional` accepts this variant.
* Two larger tapes can enter directly through `Tape.readout`.
  `Tape.Period` produces the existential block 70,71,1,72 over
  `sized` from `orbit`. `Tape.Digits` produces the witness in slot 2
  for `Witness.witnesses` from this very `sized`. `Tape.join` eliminates
  2,72,1,71,70 after applying `Witness.introduce`. `Tape.finish` removes
  the original 58 binders using the unary closure of the B formula.
* `Consumer.checkedReadout` and `Consumer.checkedCode` check the tape
  and numeric code against the explicit B formula ending in
  `B.sigmaHat.body`. `Assembly.upper` uses `Direct.withStages`.
  `Tape.uses` checks exactly [k+2] and `Tape.rows` checks both PA row
  consumers. `Consumer.consume` uses the implementation reflection predicate.

## Reuse and scope

`Reduction.discard` retains the algebra, induction on carrier subsets,
the two power graphs, an earliest Q return and the nonzero endpoint.
`Reuse.prepare` obtains the paired traversal and finite table in that
context. `Reuse.exactCut` and `Tape.exactCut` prove both directions at
the level of existence of checked tapes.

`Interval.atSize` recovers r with d = r+1 from the least positive
length in slot 70. This identifies [0,r] with [0,d). `Cells` relates
the guarded labels and the existential products. `Totality` uses both
directions, `Increment` includes the wrap to zero, and `Distributive`
reuses the four witnesses across five cells. `Safe.noZero` reads the
least row hit and the threshold inequality. The shared assembly eliminates
the local r before returning to the level in slot 1.

## Parallel producers

The UP1 assembly exports `LTF.UP1.periodInputs : OrbitInputs`. After
integration it is the argument to `Tape.ofOrbitInputs`. With a complete
`CodeInputs` value, `Consumer.viaTapes` uses our index proof and the D05–D15
fields of that record. With just the latter fields as trees use
`Consumer.viaTrees`. For D09 the alternative `Reverse.functional` has
the same slot 123 and equality 122 = 123 as `UD1.Digits.uniqueAt`.
No source imports an unmerged parallel branch.

The separately assigned P01–P09 and D05–D15 still need producers on this branch.
The zero, endpoint and predecessor rules in `Arithmetic` are available
for D05–D07. They do not supply totality of arbitrary recursions.
The unconditional `Checked Direct.readout` and the C2 input remain open.
