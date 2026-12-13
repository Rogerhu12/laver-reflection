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

The test's `assemble` takes three checked tapes for `inputStep B.embedding`,
`outputBridge B.sigmaHat`, and `Statement.pointwise`. It verifies the two
logical conversions and returns the exact B type. All three are open.
The first must relate internal tagged Tarski tables to synchronized
relations. The second compares the two graph interpretations of arithmetic.
The third needs the internal hierarchy and graphs, interpolation and
segment coherence, critical transfer, and the algebraic return and
period calculation. The external theorem does not discharge any tape.

## External interpretation

`World.upper_model W k : W.EGraph (k+2) → ∃ n, 1 ≤ n ∧ 2^k ≤ Laver.period n`
uses `World.Frame.interpolate`, `Frame.algebra`, `Valid.transfer` and
`Laver.Descending.upper_of_critical`. `Statement.target_model` interprets
the fixed pure membership sentence with C's own unary formulas.
`World U` includes external well-foundedness and separation and replacement
for Lean predicates and functions. Formula trees and indices are external.

## Checks

Lean 4.34.1. Local `lake build`, `lake env lean Audit.lean` and
`lake env lean LTF/C/Audit.lean` passed. The integration test is outside
the default glob until B is available. With both packages built run
`lake env lean --stdin < LTF/C/tests/AgainstB.lean.in`.
It passed against the concrete B dependency closure at 35f431d,
unchanged at 0d2ee9e. Audited axioms are contained in
`propext`, `Classical.choice`, `Quot.sound`.
