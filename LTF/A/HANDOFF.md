# A · Uniform truth

`LTF.A.Outer.truthEquation : Laver.Arith.PA LTF.A.Outer.TruthEquation`
has no premises. The exponent is universally quantified inside the shared
PA sentence. The syntax and the truth predicate from `4bfd800` are unchanged.

## Inputs to I

Import `LTF.A.TruthEquation` and `LTF.A.SubstituteFixed`. These terms are
in `LTF.A.Outer`.

| I at `b16ddc4` | Proof |
| --- | --- |
| `SymbolicTruth` | `truthEquation` |
| `TwoDrops` | `dropTwo` |
| `MatrixTruth` | `matrixEquation` |
| `SubstituteFixed` | `substituteFixed` |

The joint build (166 jobs) used B `d6d64f1`, D `4e31da4`, F `141878e`
and G `f446665`. All four assignments typechecked. The PA sequent from
`I.fixedUpper c A.Outer.substituteFixed` needs only `c : I.FixedProof`.
I uses the binary `B.prfTE` and also has its own proof of substitution.
The earlier I endpoint at `9ad56cb` used `B.scanForm` and needed an
extra `CertifiedScan`. No PA equivalence between these predicates is used.
The fixed ZF proof and the reverse-direction obligations in `I.assemble`
remain outside A. The main equivalence is open.

## Proof and checks

* `Model.holds_iff` treats fixed bounded syntax in arbitrary PA models.
  Definable induction constructs both bitsets in `Model.has_table`.
  `Model.Cutoff.collect` gives uniform cutoffs on internal binder intervals.
* `Model.sat_bdTruth` interprets the compiled graph. Henkin completeness
  for the shared calculus yields PA proofs of `DropTwo` and `MatrixEquation`.
  `Outer.upper_of_generated` then requires only a PA proof of `Generated B`.
* `substitute_one` constructs instances of every fixed one-parameter block.
  `LTF.A.UniqueGraph` proves `instance_functional` for variable source codes,
  assignments and outputs.

Lean 4.34.1 at `2d18566` passed a clean `lake build` (87 jobs),
`lake env lean LTF/A/Check.lean`, joint import, `lake env lean Audit.lean`,
`lake env leanchecker --verbose LT LTF` and `lake env leanchecker --fresh LTF`.
Importing all 66 A modules before the audit covered 84 modules,
3745 safe declarations and 2667 theorems. The only axioms reported were
`propext`, `Classical.choice` and `Quot.sound`. The branch build at the
same revision passed from scratch and saved its incremental cache.
