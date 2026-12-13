# Package C

**Open.** The requested closed term is `LTF.B.UpperInput`. The verifier
requires `B.check .zf tape (B.X.upper B.embedding B.sigmaHat) = true`.
There is no embedding scheme leaf in the ZF tree.

## Direct interface

`Hilbert.Tree` has axiom leaves, MP and generalization. The integration
test defines `compile` and `checked`, producing a B tape and a proof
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

Both arguments remain open. In `prepared`, the nine-witness context and
the derived facts must give `Statement.backwards LocalProduct.input`.
In `readout`, `Direct.enriched` must give `fromB B.sigmaHat.body`
at a natural index. Remaining work in the object theory includes

1. Obtain the coordinate and code witnesses of `Motion.localTests` from
   the concrete elementary clause. Prove the corresponding tests for
   restrictions, segments and existential interpolation.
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

Lean 4.34.1. The B tests are outside the default glob. In a joint
checkout with B at ba696f7, build both packages and run

```sh
{ echo 'import LTF.B.FinalRows'
  cat LTF/C/tests/{AgainstB,OpenB,Direct,Rank,Growth,FinalRows}.lean.in
  cat LTF/B/tests/AgainstC.lean.in
} | lake env lean --stdin
```

The full joint test passed on afecc1a. `Direct.lastRows` checks B's PA theorems
`target_PA` and `finalRows_PA` with the same two pending ZF tapes.
The reported axiom dependencies are contained in `propext`,
`Classical.choice` and `Quot.sound`.

The extended test below also uses `LevelQuery` and `StrictTail`.
Its compilation is pending. It checks pair closure in both actual
levels and the last two strict inequalities under local atom tests.

```sh
{ echo 'import LTF.C.LevelQuery'
  echo 'import LTF.C.StrictTail'
  cat LTF/C/tests/{AgainstB,OpenB,Direct,Rank,Growth,Pairs}.lean.in
} | lake env lean --stdin
```
