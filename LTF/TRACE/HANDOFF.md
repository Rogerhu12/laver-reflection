# TRACE

The branch starts at the checked JOIN commit
`3879632e6a185a66a4bc08c7148396e9c95f782d`.
Only the dependency closure of the required UG1, UG2 and UG3 proofs is
imported. UG4 is already part of JOIN.

## Geometric input

`LTF.TRACE.segment : Checked Direct.segmentInput` is defined without
geometric parameters. `TRACE.Check.accepted` checks its exact tape.
`TRACE.Check.pure` checks that it uses no added embedding instance.
`Direct.withTail TRACE.segment` takes the unchanged arithmetic tail.
The arithmetic tail remains the separate readout obligation.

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

Run 49189654876 for revision 8f9fe300 compiled UG3.Interpolate and
TRACE.Before, together with the rank and satisfaction preliminaries.
Three remaining errors concerned executable list instantiation, an
equality rewrite and the elaboration budget in RankGrowth. The next
revision repairs them while retaining the default heartbeat limit.
The closed segment and full audit await the next CI result.
No external model claim substitutes for a syntactic derivation.
