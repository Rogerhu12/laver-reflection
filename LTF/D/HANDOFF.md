# D2 · Uniform trial coordinates

The intended closed theorem is `LTF.D.Internal.Supply.dataProof` in
[SupplyProof.lean](SupplyProof.lean). Its type is the original
`PA Supply.dataSentence`. [SupplyLink.lean](SupplyLink.lean) instantiates
`I.Coordinates`, `I.trials`, `I.Plan.lower`, `Decode.useLength`,
`Decode.finish` and `I.assembleAll`. The other inputs remain separate.

In `integration/H5` at `43971326`, `Remaining.d` has exactly the type of
`LTF.D.coordinateSupply`. Import `LTF.D.SupplyLink` and use
`LTF.D.groupedLower candidate test h.cover matrix` after the existing
`readMatrix` call. This supplies the coordinates, merges the given cover
and uses the same grouped test for the remaining plan arguments. The
`reading` example checks the two argument types with arbitrary signs.
This branch leaves the endpoint files to H5.

## Construction

* Work with the strict row-one orbit B in one table. For arithmetic
  index k the checker uses H = k + 5 + 1 and path length k + 1.
* [RhoPower](RhoPower.lean) and [JumpInduction](JumpInduction.lean) build prefix rows
  with shifts w(i) = (H + 1) · 2^i. The final row J shifts every orbit
  index at or above H by D = w(H). At prefix i the second application
  reaches i + 2w(i), one index before i + 1 + w(i+1).
  [FirstJump](FirstJump.lean) gives the guard and strict initial gap.
  These modules reuse the D work on ltf/d-next at 495117ca.
  The sampled column itself becomes L via sampleTip and fromLaunch.
* Use B,L,U,R,V,T at stages 0 through 5. On J-images the table
  product J * J acts as J. Its composition square P fixes the segment
  below the head of L and carries L to R and U to V.
* [SyncRun](SyncRun.lean) retains the penultimate column to transport
  the next edge. [PathPack](PathPack.lean) appends every second image
  starting at T in radix s^(H+1). The selected orbit extends to
  H + 5D + 2D(k+1) + 1, so every required address is strictly in range.
* [SyncBands](SyncBands.lean) and [TrialGoal](TrialGoal.lean) supply
  the original block matrix. The existing `blockData` and `packTriple`
  perform all coordinate and realization packing.

## Verification

The inherited Allocate module built at 57214ca. The starting main
revision also has the qualified Step.residueSub in ActionCut.
Use the integration run on the exact branch head for the new Lean
sources, joint imports, axiom reports and kernel replay. Verification
of these new declarations is pending.
