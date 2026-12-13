# Fixed period assembly

Import `LTF.A.Period`. The conclusion of `LTF.A.Period.assemble` is
`Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN)`.
The proof is conditional.

* `lower` uses the implementation implication supplied by `I.Plan.lower`
  and `I.Direct.Recode independent implementation`. The latter covers
  every internal block, assignment, proof, instance and translation.
  The plan still needs coordinates, extension, zero, move, tail, matrix,
  names and the initial bound.
* `upper` needs a checked `B.UpperInput` named `c` and `Tape c`.
  In slots `(u,q,d,k)` the generator packet checks `d,q` for `k`,
  substitution closes `fixed` at `single k` to `u`, and the implementation
  translates `u` to `q`. The conversion supplies `e,v`. In
  `(v,e,u,q,d,k)`, `row` selects `(v,u,e,[k],fixed)` for the independent
  translation and proof. Only the arithmetic instance `u` must be kept.
  Both the tape and the translated formula may change.

Formation, substitution, generation given `c`, and both truth readbacks
use proved results. The two tape conversions and the inputs above remain
external. The independent statement is unchanged.
