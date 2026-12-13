# A · Uniform truth

Import `LTF.A.TruthEquation`. The closed proof is
`LTF.A.Outer.truthEquation : Laver.Arith.PA LTF.A.Outer.TruthEquation`.
There are no premises. The exponent is bound inside the original sentence.
The statement matches `LTF.I.SymbolicTruth` in I at `7535413`.

* `Model.holds_iff` treats each fixed bounded syntax tree at every assignment
  in every model of the shared PA schemas. `Model.has_table` constructs the
  two bitsets by definable induction. `Cutoff.collect` handles whole internal
  binder intervals, including nonstandard ones.
* `Model.sat_bdTruth` interprets the existing compiled graph. The Henkin
  argument in `Model.completeness` yields actual shared PA proofs
  `Outer.dropTwo` and `Outer.matrixLaw`. The PA block argument gives the
  stated closed equation.
* `Outer.upper_of_generated B` now needs only `PA (Outer.Generated B)`.
  The binary translation and proof-checker slots and the three quantified
  inputs to `Outer.RFN B` are unchanged. Generation, trial supply and witness
  recovery remain separate obligations. The main equivalence is open.

`lake build LTF.A.TruthEquation` passed on Lean 4.34.1. The axiom check for
the closed derivation reports `propext`, `Classical.choice`, `Quot.sound`.

## Assembly inputs

In I at `9ad56cb`, supply `Outer.dropTwo` for `TwoDrops`,
`Outer.matrixEquation` for `MatrixTruth` and `Outer.substituteFixed` for
`SubstituteFixed`. Import `LTF.A.SubstituteFixed` for the last proof.
It constructs a substitution support for every internal exponent.
`LTF.A.UniqueGraph` proves `Outer.instance_functional` with the source,
assignment and both outputs universally quantified. `lake build LTF.A.Check`
passed, including the three closed interface checks and axiom inspection.
