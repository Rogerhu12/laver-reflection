# C3 arithmetic readout

The branch starts at U1 `7bc3d0b`. It includes the Readout modules shared
by `ltf/c3-next` and main. The recovered eleven-file increment is
`82d4440`. [The first full integration run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49149051779)
on `cfed990` checks the table and assembly through `Assembly.lean`. `Consumer`
and the Readout-specific `Audit` were added afterward. The subsequent fixes bind the generator representative before
generalization and use explicit equality substitution on the natural-number
predicate. Only the visibility of `First.trans` changed in the original
Readout files.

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

The separately assigned P01–P09 and D05–D15 still need producers on this branch.
The zero, endpoint and predecessor rules in `Arithmetic` are available
for D05–D07. They do not supply totality of arbitrary recursions.
The unconditional `Checked Direct.readout` and the C2 input remain open.
