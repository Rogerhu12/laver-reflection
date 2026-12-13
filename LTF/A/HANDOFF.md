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
