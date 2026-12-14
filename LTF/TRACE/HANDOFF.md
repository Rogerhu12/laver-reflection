# TRACE

The branch starts at the checked JOIN commit
`3879632e6a185a66a4bc08c7148396e9c95f782d`.
Only the dependency closure of the required UG1, UG2 and UG3 proofs is
imported. UG4 is already part of JOIN. The branch normally merges
main at `f593ffa9d5a3f7b001e7c2e6bb5a8a46d707cccd` to consume the
checked PERIOD readout, then the checked SUPPLY main at
`c28bca64892ab7a1ceb7cb9462b22888b868ab88`. The readout implementation is unchanged.

## Geometric input

`LTF.TRACE.segment : Checked Direct.segmentInput` is defined without
geometric parameters. `TRACE.Check.accepted` checks its exact tape.
`TRACE.Check.pure` checks that it uses no added embedding instance.
`Direct.withTail TRACE.segment` takes the unchanged arithmetic tail.
TRACE.Upper now fills that argument with PERIOD.readout.
`TRACE.input : B.UpperInput` has no arguments. Its uniform pure ZF
proof code is checked by TRACE.proofCode. The PA theorem
TRACE.implementationUpper uses the implementation predicates.
TRACE.independentUpper still requires `A.Period.Tape TRACE.input`,
the specific writer tracked by EXPORT. No independent final equivalence
is claimed here.

`TRACE.geometry : JOIN.GeometryRest` uses the existing UG1 proofs for
limit ordinals, inclusion and restriction elementarity. It supplies
UG2.readingsFrom with the C2 totality and left identity proofs.
The four absolute graph tests and all four G06 inputs are filled by
the corresponding UG1 proofs in TRACE.Rank.

The UG3 interpolation now begins at `Before.input`. RankSquare.common
provides a common lower rank directly from the hierarchy. Interpolation
then proves table closure through `Before.early` and `Before.closure`.
The agreement proof uses `Before.body`. These constructions retain the
same right factor, old trace and bound witnesses.

The source guard is `Height.oldTrace`, including `clean 3`. C2's
guarded consumer handles G23 and the seven interpolation witnesses.
UG4 supplies the diagonal transport at the JOIN consumer.

## Verification

The closed geometry is consumed unchanged by Direct.withTail. The
identity TRACE.joinedInput checks that the PERIOD joined consumer uses
the same input, and PERIOD.joinedConsumer TRACE.geometry is instantiated
at that input. TRACE.numeralInstances applies B.concrete_numeric to this fixed input:
the generator is primitive recursive and uses the single added instance
at k + 2. This assertion is about Lean's natural numbers.
TRACE.internalInstances separately applies B.target_PA and B.finalRows_PA,
yielding actual internal PA proofs for the same generated proof and goal.

Source revision `2239f81c21a2c0b65ef677e52507ad0d96382d9a` passed
[Integration, attempt 2](https://github.com/Rogerhu12/laver-reflection/actions/runs/49213109315/attempts/2):
full build, joint import, type/axiom audit, complete module replay and
entry-point fresh replay. The audit covers 1585 modules, 66163 safe
declarations and 45323 theorems, with only `propext`, `Classical.choice`
and `Quot.sound`. The verified inventory and replay evidence are in
[artifact 16722986733](https://github.com/Rogerhu12/laver-reflection/actions/runs/49213109315/artifacts/16722986733).
The pinned toolchain is Lean 4.34.1; heartbeats, toolchain and CI are unchanged.
Attempt 1 timed out after complete module replay; attempt 2 reused its
saved build cache and passed both replay gates on the identical source.
The independent final comparator was skipped. No external model
consequence is used in the syntactic proof.

## Independent writer

EXPORT can consume the actual fixed tree
`Tree.mp (Tree.mp Direct.newJoin (C2.Geometry.segmentTree TRACE.complete))
PERIOD.readTree : Tree Direct.exactTarget`.
Both source trees compile to the tapes used by TRACE.input. This avoids
an inverse operation on arbitrary Checked values.

The existing narrow consumer is `A.Period.Uniform`, equivalently
`A.Period.Tape TRACE.input` by `A.Period.tape_iff_uniform`.
It keeps the same closed arithmetic instance in the writer's output.
The general Recode inputs Ordinary and ProgramRows are not needed for
this fixed-period obligation.

The checked B3 source `d8d6a52e23f127d5af602c05d02288278c36a503`
supplies the independent Built, MP/generalization and internal numeral
rows in ten Recode files: Branches, Bridge, Cut, Digits, Frame, Horn,
Internal, Numerals, Place and Rows. It does not close the sixteen
logical/ZF leaf producers required by a fixed Tree-to-Built compiler.
The numeral formulas also differ from B's pack syntax; their common
internal index alone does not give equality of codes.

B4 source `ec5cb8de778af2acf7f5e01bf19f4af9866bc169` supplies actual
pure ZF Trees `Natural.towardsFormal/towardsOriginal` and
`Iterate.Low/MulLow/PowLow.forward/reverse`. Their existing compiler
outputs implementation proofs. Reuse the Trees through the independent
compiler. The existing `Body.Witness.direct` has direction E_B to the
Challenge formula; EXPORT needs the reverse direction. The added range
condition for its first critical point follows from the same sequence
map and the same initial graph entry. The natural guard under
elementarity and the omega biconditional require both natural bridges.

The independent writer remains open. No independent final equivalence
is claimed by TRACE, and the final comparator remains a separate gate.
