# TRACE

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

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

Source revision `059efb9c5acb4ac594bd6fc626689ea4ad45bbde` passes
the full build, joint import and type/axiom audit in run 49205554477.
Each merged revision requires its own build, joint import, type checks
and axiom audit.
The verification record must be read at its exact source revision.
The independent writer A.Period.Tape TRACE.input is still owned by EXPORT.
The independent comparator is therefore not a completion claim for TRACE.
No external model consequence is used in the syntactic proof.
