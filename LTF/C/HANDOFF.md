# Package C

**Open**. B requires a closed term of type `LTF.B.UpperInput`. Its field
`correct` checks a pure ZF tape against `X.upper embedding sigmaHat`.
The shift is two, with no axiom of the embedding scheme in that tape.

## Pure ZF derivations

`Hilbert.Tree` has only axiom leaves, MP and generalization. In
`tests/AgainstB.lean.in`, `compile` returns a tape accepted by B and
`checked` proves the corresponding `B.Prf .zf` equation on its code.
Results with implications retain their object-language antecedents.

* `criticalDiagonal` derives the first point of a definable diagonal
  in a transitive bound. `Restriction.graphAgreement` and
  `traceAgreement` separate the restriction and prove agreement on queries.
* `Reflection.transfer` derives an existential witness in the smaller
  domain from Tarski clauses, the relevant codes and agreement.
* `Height.fromInterpolation` cuts the image trace, proves simultaneous
  right-step and height membership and strict descent.
  `Height.unitFromInterpolation` uses separation and foundation to
  obtain a unit in a nonempty right-closed family with bounded coverage.
* `Induction.guardedProof` derives induction on the generator's natural
  predicate from infinity, extensionality and separation.
  `Right.rightSurvives` applies it to two graphs. At every internal
  index with both entries the indicated critical point is least and
  the right power differs from the unit, given the displayed graph laws.
* `RankRule.uniqueness` proves uniqueness of hierarchy values by a first
  discrepancy. `Diagonal.transfer` uses local image tests for individual
  segments to transport the first diagonal. `Orbit.deriveNatural` proves
  least positive return. Its graph starts with the generator at index 0.
* `PairExt.compare` derives equality of clean graphs by uniqueness of
  Kuratowski pairs and extensionality. `Lift.commute` derives the image
  graph equation from pair and membership preservation and functionality.
  `Distribution.derive` proves left distributivity from total functional
  multiplication and the specified readings on each pair.
* `LocalProduct.reduce : Tree (imp LocalProduct.input Stage.output)`
  combines this result with all-column
  descent, least return and right-power survival. The existential witnesses
  for the tables and height relations are shared. `Statement.reverseTwo`
  implements the shift by two without renaming either large formula.
* `HeightInduction.derive` takes a least counterexample among realized
  heights and proves set induction for the multiplication graph.
  `Reduction.reduce` then removes all height and representation data.
  Both power graphs fix the only permitted value at index zero.
* `Squares.fromAlgebra` proves by internal induction that on each right
  power x, multiplication by the generator has the same value as x acting
  on itself. Only the backward recurrence is needed.
* `Cut.escape` derives an edge crossing a transitive cut from a moved
  comparable point in the cut, fixed points below the first critical
  point and a sequence reaching outside. The proof uses induction on
  the internal index and the backward recurrence.

* `RankStep.rankStep` proves membership and inclusion along the rank
  recursion by a first failure of transitivity. `Atom.square` uses the
  member-atom Tarski clauses for the graph square.
* `Alpha.sound` produces an implication proof when a change of binders
  passes its syntactic tests. `EntryCanon.canonical` also converts the
  two presentations of a singleton in the Kuratowski pair.
* `ChainTail.triples` obtains the last two links and all three bounds.
  `OpenB.tailPrf` checks it from B's successor, map and iteration clauses.
* `NoCycles.noTwo` uses separation to exclude a two-cycle on nonunits
  with possibly different right factors. `noLoop` identifies the vertices.

* `RankBridge.rule` changes the two nested hierarchy queries to the
  graph test used in the first-discrepancy proof. `RankBridge.level`
  gives transitivity at any queried index in a transitive domain.
  `SuccTrans.transfer` places the top index inside that domain.
  `Endpoint.low` and `Endpoint.high` specialize to the two heights.

## Exact downstream test

`OpenB.exact_matrix` unfolds B's embedding at its actual nine bound
names. `Direct.joinPrf` checks a pure ZF proof of
`geometry → arithmetic → B.X.upper B.embedding B.sigmaHat`.
`Direct.assemble : Checked geometry → Checked arithmetic → B.UpperInput`
applies two MPs. Both argument tapes remain open. With those same
arguments, `Direct.downstream` instantiates `B.concrete_numeric` including
the list of uses `[k+2]` on Lean naturals. This direct route
bypasses the separate three-premise conversion via `Statement.pointwise`.

1. `Direct.geometry` is the universal closure of the nine-witness
   sequent with goal `Statement.backwards LocalProduct.input`. Construct the
   hierarchy restrictions and internal satisfaction tables. Establish
   reflected interpolation and common segment tests, including the
   hypotheses of `Distribution.readings`. Construct the
   multiplication and power graphs and prove the displayed local laws.
2. `Direct.arithmetic` is `outputStep Reduction.output (fromB B.sigmaHat.body)`.
   Prove the return length is a power of two, identify the classical table
   on the left orbit, lift right powers, derive the least period bound and
   realize the encoded certificate using B's arithmetic graphs.

`Direct.withTail : Checked segmentInput → Checked readout → B.UpperInput`
supplies the final two links in the first obligation and both squaring and
the exclusion of two-cycles in the second. `newJoinPrf` verifies this
version of the implication against the same B verifier.

## External interpretation

`World.upper_model W k : W.EGraph (k+2) → ∃ n, 1 ≤ n ∧ 2^k ≤ Laver.period n`
uses `World.Frame.interpolate`, `Frame.algebra`, `Valid.transfer` and
`Laver.Descending.upper_of_critical`. `Statement.target_model` interprets
the fixed pure membership sentence with C's own unary formulas.
`World U` includes external well-foundedness and separation and replacement
for Lean predicates and functions. Formula trees and indices are external.

## Checks

Lean 4.34.1. Earlier local `lake build`, `lake env lean Audit.lean` and
`lake env lean LTF/C/Audit.lean` passed. The integration test is outside
the default glob until B is available. With both packages built run

```sh
cat LTF/C/tests/{AgainstB,OpenB,Direct}.lean.in | lake env lean --stdin
```

The joint test passed against B at 9141f25. Audited axioms are contained in
`propext`, `Classical.choice`, `Quot.sound`.

The component proofs in `RankBridge` and `SuccTrans` passed
individual Lean checks. Their final assembly in `Endpoint`, the new
audit lines and the following tests are pending a complete build.
The test uses the two actual rank stage subformulas and ignores the
unused function clause. The command is for a joint checkout with B.

```sh
{ echo 'import LTF.C.Endpoint'
  cat LTF/C/tests/{AgainstB,OpenB,Direct,Rank,Growth}.lean.in
} | lake env lean --stdin
```

`tests/Growth.lean.in` is unverified source. It uses separation-based
induction for transitivity of the natural index, then retrieves the
predecessor of any given sequence entry. The intended invariant is
that each sequence value moves up whenever its image is below the
domain height. `CriticalMove.members` remains an object-language
premise of this invariant. `Direct.withStages` still requires both
`Checked prepared` and `Checked readout`. Keep the three-fragment
`Direct.assemble` interface for downstream users.
