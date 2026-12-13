# D2 · Uniform trial coordinates

The closed theorem in [InternalTrial](InternalTrial.lean) is
`LTF.D.coordinates : Laver.Arith.PA LTF.D.Internal.Supply.dataSentence`.
[SupplyProof](SupplyProof.lean) exposes it as `Internal.Supply.dataProof`
and derives `jointSupply`. For every arithmetic length index, this last
sentence puts `slots.source` and `slots.checked` under one realization
and a single block of 31 hidden fields. The two cells, the strict
displacements and `fitsZeroF` therefore use the same data.

## Integration

[SupplyLink](SupplyLink.lean) applies `I.trials`, `I.Plan.lower` and
`Decode.useLength`. It checks partial applications of `Decode.finish`
and `I.assembleAll` and checks the exact output of `packTriple`.

In `integration/H5` at `43971326`, `Remaining.d` has the type of
`LTF.D.coordinateSupply`. Import `LTF.D.SupplyLink` and use
`D.groupedLower candidate test h.cover matrix` after the existing
`readMatrix` call in `lower`. This supplies the coordinates, merges
the given cover and uses the same grouped test throughout the plan.
The example for `reading` checks the two argument types for arbitrary
truth and level formulas. The endpoint files stay with H5.

## Provenance

The D proof modules through `InternalTrial` and `Consumer` match
`ltf/d-next` at `c8295ea3d0ad`. The construction takes H = k+6, selects
columns 1, 2, 5 and 6 for the two bands, and packs targets 9+4i
for every i through k+1 from one orbit. `Coordinates.blockData`
recovers all coordinates. The earlier two-step variant is available
at `be208839` and is omitted from the shared build.

The inherited Allocate built at 57214ca. The base already qualified
`Step.residueSub` in ActionCut. Check the integration run for the
branch head for the joint imports, axiom reports and kernel replays.
Verification of the added integration declarations is pending.
