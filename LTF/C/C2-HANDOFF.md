# C2 geometry

Base `5ef4d3f`. The first commit restores eight modules with explicit
critical sequence lookups and recursive proof trees. Readout is unchanged.

The geometry uses `clean 3` in both `Height.recognize` and
`Height.traceData`. Without that restriction an extra member of the input
trace invisible on the square can create a membership cycle through the
column. This changes the intermediate formula of `Direct.segmentInput`.
The final B verifier and statement remain fixed.

* `RankColumns` takes the power bounds from the actual source and constructs
  a common table at each internal limit, uniformly in the pool and height set.
* `HeightGraph` separates trace-height pairs. On the identity all heights
  are allowed. For a nonidentity the graph recovers a representative with
  the specified value at gamma.
* `PoolSeeds` uses the last edge of the actual critical sequence to admit
  graph 5. `SeededTable` constructs a pool with the height tests, the two
  seeds, first row, height graph, recording and covering. Its plain pool
  does not guarantee elementary transfer. `filtered` supports further
  qualification. `TableColumns` still consumes interpolation.
* `MembershipImage.units` reduces the right unit to transfer of the
  restriction of membership on earlier levels. This transfer is open.
* `ConjunctionCode` constructs a single conjunction code for arbitrary
  internal operands and reads it on all assignments in both truth sets.
  `NoWitnessCode` constructs a single universal negation code for the
  inner gap test, with its readings on both sides under every assignment.
  `PointLimit` reduces the limit test to two local satisfaction readings.
  `SeededDirect.finish` takes `Checked SeededDirect.remaining` and returns
  `Checked Direct.segmentInput`. `SeededDirect.withTail` exposes the B input.

The residual formula requires the readings and the implication from the
constructed data to the local product. Open work includes qualification
and transfer of the truncated right factor, interpolation, right unit,
distribution, orbit and diagonal data. The segment tape is not closed.
[Build 49184964114](https://github.com/Rogerhu12/laver-reflection/actions/runs/49184964114)
passed for `6449ef85f1d873a5e982642e61a22f7a899fef68`. This branch
checks the conditional construction above. The joint proof follows
`integration/TRACE` from JOIN, using the guarded C2 consumer there.
No PA derivation is claimed here.
