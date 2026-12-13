# A · Arithmetization and outer PA

All names below are in `LTF.A`. The proof target uses `Laver.Arith.PA`.
`Outer.proof_sub` proves admissibility of simultaneous substitution for
the shared calculus, including induction, open hypotheses and eigenvariables.

The internal grammar uses scope slots, innermost first. `Code.cons a b` is
`2^a * (2*b+1)`, with 0 for nil. `Tm.code` and `Bd.code` pair a tag with two
fields, padding unused fields by zero. `Block.code` pairs the number of
leading existentials with the matrix. `Block.read_iff`, `formG_spec`,
`getG_spec` and `substCode_code` concern standard numbers. The bounded
predicates are syntax trees. These results do not imply uniform PA truth.

Build with `lake build LTF.A.Outer LTF.A.Block LTF.A.Form LTF.A.Drop`.
These targets passed locally with Lean 4.34.1. Integration in progress.

`Outer.RFN B` binds b, a, d separately. `Outer.rfn_spec` gives its exact
standard semantics. `B.translate` and `B.prfTE` take two arguments, in slot
order (closed arithmetic code, translated code) and (proof, conclusion).
`Outer.shape_sigma` is an unconditional derivation for a symbolic singleton.
`Outer.upper` requires `PA (Outer.Generated B)` from B/C and
`PA Outer.TruthEquation` (open). The latter is stronger than both
`Outer.equation_standard` and `sigmaTruthGround`. All four files
Apply, Length, Reflection and TruthPA build in Lean 4.34.1.

## Uniform truth

`Outer.truth_of_matrix` reduces the closed equation to PA proofs of
`Outer.DropTwo` and `Outer.MatrixEquation`. Both are still open in this batch.
`Model.completeness` converts validity in every model of the shared schemas
to an actual PA derivation. `Model.square` and `Model.tb_unique_cross` work
also at nonstandard cutoffs. The local builds of Internal, Henkin and
TermUnique passed. The axiom checks for these results are contained in
`propext`, `Classical.choice` and `Quot.sound`.

`Outer.internal` takes graph generation, truth, trial supply and witness
recovery as implications in PA. This gives no unconditional equivalence.
