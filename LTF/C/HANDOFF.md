# Package C

**Open.** The requested closed term is `LTF.B.UpperInput`. The verifier
requires `B.check .zf tape (B.X.upper B.embedding B.sigmaHat) = true`.
There is no embedding scheme leaf in the ZF tree.

## Current geometric deduction

`AppliedCut.checkedFacts : Checked (OpenB.universal AppliedCut.conclusion)`
is a closed tape for the deductions below. In particular, when X and
Y are in the domain level and the original graph maps X to Y, the
restriction to X belongs to the domain level and maps X into Y. The
membership test gives the range bound on every input in X. `AppliedCut.tail`
obtains both restrictions on the same strict terminal triple of ordinal
values. A further argument must identify the images of the corresponding
rank levels to obtain the analogous restrictions on those levels.

`InternalCut.checkedFacts : Checked (OpenB.universal InternalCut.facts)`
adds actual power sets and removes the auxiliary pair-closed bound
from the cut theorem. At either level V, if X and Y are in V and the
graph is total and single-valued on X with values there in Y, the
restriction exists in V, maps X to Y and agrees on every input in X.
There is no requirement on the graph outside X.
`RankCover` provides a common set containing both sets as subsets.
`RankPower` bounds its power set and iterates once more to contain
the ordered pairs. `Envelope.derive` and `InternalCut.domain`,
`InternalCut.target` implement this in the two concrete stages.

`FixedMotion.checkedFacts : Checked (OpenB.universal FixedMotion.facts)`
is closed. It derives membership transfer, strict growth at internal
indices, the last two strict steps and nested levels on one hierarchy,
transitivity, ordinal inclusion, pair and subset closure, and bounded
restriction in the two levels named by the concrete embedding formula.

`AppliedCut.finish` has result type `Checked Direct.segmentInput`.
It still takes the open sequent
`Seq (AppliedCut.conclusion :: ChainTail.result :: OpenB.context) Direct.segmentGoal`.
The latter goal is `Statement.backwards LocalProduct.input`.
`AppliedCut.consume` uses the exact `Direct.withTail` with this result
and the separately required `Checked Direct.readout`.

## Direct interface

`Hilbert.Tree` has axiom leaves, MP and generalization. The joint module
`LTF.Integration.FixedTape` defines `compile` and `checked`, producing a B tape and a proof
of the corresponding `B.Prf .zf` equation. `OpenB.exact_matrix` opens
B's embedding at its nine actual witness names. `Statement.reverseTwo`
uses the two successor tests without changing either unary formula.

* `Direct.assemble : Checked geometry → Checked arithmetic → B.UpperInput`
  is the interface used by B's three-fragment integration test.
* `Direct.withStages : Checked prepared → Checked readout → B.UpperInput`
  also supplies both level transitivity proofs, the final two links,
  conditional growth, squaring and exclusion of nonunit two-cycles.
  `Direct.fromStagesPrf` verifies the implication with these antecedents.
  `Direct.numeric` has the exact list of scheme uses `[k+2]` on Lean naturals.

C2 asks for `Checked Direct.segmentInput`, the first argument of
`Direct.withTail`. The tree `Direct.prepare` reduces that problem to
`Checked Direct.prepared`. Both this and the arithmetic argument remain open. In `prepared`, the nine-witness context and
the derived facts must give `Statement.backwards LocalProduct.input`.
In `readout`, `Direct.enriched` must give `fromB B.sigmaHat.body`
at a natural index. Remaining work in the object theory includes

1. Extend the atomic transfer to restrictions, hierarchy segments and
   existential interpolation. Identify the images of the lower rank
   stages and hence the bounds for the chosen right factors.
2. Construct the restricted embeddings and the set of traces. Prove
   `Height.interpolation` for each column and `Distribution.readings`
   for each query, with one common multiplication graph.
3. Construct the two power graphs with `Stage.links`, `Orbit.graphLaws`,
   `Right.powers` and the witnesses of `Stage.criticalData`.
4. Prove the least return length is a power of two. Identify the table
   on the orbit, transfer right powers, prove the least period bound
   and realize the certificate with B's arithmetic graphs.

## Pure ZF proofs

The antecedents of implications are part of the object-language formulas.

* `RankRule.uniqueness` and `RankStep.rankStep` use least discrepancies
  for uniqueness, transitivity and level inclusion. `RankBridge.level`
  converts the hierarchy recursion, using `EntryCanon.canonical` for the
  two pair tests. `OpenB.domainPrf` and `targetPrf` consume B's own
  rank-stage and limit formulas.
* `RankPair.derive` takes a strict upper bound for the indices of two
  elements and proves closure under unordered pairs. `LimitPair` derives
  the required directedness. `LevelQuery` constructs Kuratowski pairs
  with the three witnesses required by the query formula.
* `Ordered.inject` proves injectivity of the ordered pair, including the
  repeated-coordinate case. `Coordinate.read` evaluates a membership test
  at the named coordinates. `Coordinate.move` identifies the transported
  values by functionality on the respective domains.
* `SlotPair.construct` builds the ordinal two, indices and tagged
  membership atom. `Tuple.construct` supplies the source assignment.
  `AtomicClause.derive` projects the two Tarski rules from the actual
  embedding clause. `MemberTest.membersPrf` checks the implication
  `OpenB.elementary → CriticalMove.members` in B's pure ZF verifier.
  No local truth or assignment hypothesis remains in this implication.
* `OrdinalIndex.derive` puts the indices below the height into the
  corresponding top level. `Nested.derivePrf` supplies a single hierarchy
  with nested stages at the three strict terminal witnesses.
* `LevelSubset.derive` and `BoundedGraph.derive` place a graph in a
  rank level via a smaller pair-closed set. `TruncatedMap.derive` uses
  separation on an unrestricted graph, proves the cut is in the level,
  gives the domain, uniqueness and range, and preserves every lookup
  on the cutoff. Its bounds concern the values on the cutoff only.
* `OpenB.tailPrf` obtains the last two steps and three domain bounds.
  `NatTrans.derive`, `Predecessor.derive` and `Growth.derive` work at
  internal indices. `Motion.growPrf` uses local membership-atom tests
  for strict movement. `StrictTail.closedProof` gives the two strict
  inequalities on one triple of witnesses under these local tests.
  `Cut.escape` finds a step crossing a transitive cut.
* `Restriction.graphAgreement` and `traceAgreement` use separation.
  `Reflection.transfer` reflects a witness from the displayed truth
  clauses. `Height.fromInterpolation` separates the image trace and
  proves strict height descent. `HeightInduction.derive` gives carrier
  induction by a least realized counterexample height.
* `Atom.square`, `Lift.commute`, `PairExt.compare` and
  `Distribution.derive` handle image entries and distributivity.
  `Diagonal.transfer` and `Right.rightSurvives` transport least diagonals
  and give nonunit right powers. `Orbit.deriveNatural` gives least return.
  `Reduction.reduce` removes height witnesses. `Squares.fromAlgebra`
  and `NoCycles.noTwo` give further consequences on the same graphs.

## External interpretation

`World.upper_model W k : W.EGraph (k+2) → ∃ n, 1 ≤ n ∧ 2^k ≤ Laver.period n`
uses `Frame.interpolate`, `Frame.algebra`, `Valid.transfer` and
`Laver.Descending.upper_of_critical`. `World U` includes external
well-foundedness and separation and replacement for Lean predicates and
functions. The formula trees and indices are external. This theorem
does not supply a tape.

## Checks

Lean 4.34.1. The separate build at bcf009d completed all 86 jobs.
The joint test including the two pair closures, strict inequalities,
B's final rows and its consumer test passed with B at ba696f7.
The reported dependencies are contained in `propext`,
`Classical.choice` and `Quot.sound`.

After merging main at 7630ac1, `LTF.C.FixedStages` imports the real
`LTF.Integration.FixedTape` and `LTF.B.FinalRows` and compiles against
them. It replaces the separate rank, growth, final rows and pair tests.
`Direct.lastRows` checks B's PA deductions on the same two pending tapes.
The older three test fragments are for separate builds without the
joint module. Do not import both copies.

The branch build at 80a0bec passed all 370 jobs. The branch workflow
skips full replay. The five additional modules Tuple, MemberTest,
Nested, Truncated and TruncatedMap passed individual Lean checks.
FixedCut and FixedMotion passed the same checks including `#print axioms`
for the concrete deductions, with the three standard dependencies above.

`InternalCut.dataPrf` compiled against the joint B verifier. The
reported axioms of the endpoint proofs and `InternalCut.checkedFacts`
are the three standard dependencies listed above.
`AppliedCut.dataPrf`, `finish` and `consume` compiled with the same
reported dependencies. Kernel replay of `LTF.C.AppliedCut` passed.
