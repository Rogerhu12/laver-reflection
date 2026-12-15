# Fixed period assembly

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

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

## A4 with L1 and H5

The A4 branch keeps `Period.lean` from `aa3553f` unchanged and merges
`main` through `3a28226`. Import `LTF.A.PeriodReduction` for the results
below. [PeriodAudit.lean](../../../../LTF/A/PeriodAudit.lean) applies the original three
theorems at their consumer types and checks the general comparison as well.

For the route recommended in R1 §2 (`integration/R1`, `42f03ca`) when
retaining the grouped implementation implication, fix one `c : B.UpperInput`.
In `LTF.A.Period` the two equivalences of derivability are

```lean
tape_iff_uniform c : Tape c ↔ Uniform
recode_iff c : Recode implementation independent ↔ Tape c ∧ Ordinary
```

* `Uniform` universally closes `writer` in PA. For every internal k and
  every u obtained by substituting `[k]` into `fixed`, produce e,v checking
  the independent translation of u and its proof. In the forward direction
  `B.generator_PA c` supplies d,q at k and `I.translateOutput` checks q at
  this u. In the reverse direction the writer ignores d,q.
* `Ordinary` retains the source shape, instance and proof in (q,u,d,a,b).
  It assumes that no k recognizes **u** as a period instance and that the
  ordinary translation relates u to q. It must produce the independent
  output on the same u. Recognition is tested even for a different b,a.
  The two independent output predicates ignore those outer slots.

The tests apply both routes from the R1 review (`a0b230c`) to the H5
implementation in [FromL1.lean](../../../../LTF/H/FromL1.lean).

* `Audit.grouped` applies `Period.lower` to
  `Endpoint.FromL1.lower (L1.Fixed.leaves o) h` and the full
  `hc : Recode independent implementation`. Pairing this with
  `Period.upper c t` gives the requested independent equivalence with
  `t : Tape c`. Neither direction of the goal is assumed.
* To populate the existing `Remaining.ic`, the second example calls
  `Endpoint.FromL1.remaining` with `(recode_iff c).mpr ⟨t,rest⟩` for
  `rest : Ordinary`, and passes the result to `Endpoint.endpoint`.
  Conversely `tapeOfRecode c ic` supplies the packet check from ic.
  The general comparison is also tested at `I.Direct.compare`.

The grouped lower inputs, hc, c and a proof of the uniform writer are
still needed for the A4 route. The equivalences do not construct either
general conversion or the writer unconditionally.
