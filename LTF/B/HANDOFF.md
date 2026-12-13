# B · Arithmetic verification and generation

Import `LTF.B.FinalRows` for the PA derivations, `LTF.B.Graph` for the
binary graph and `LTF.B.Equations` for the ground tests. All names below
are in `LTF.B` unless qualified.

## Statement and input

* `prfTE : Laver.Arith.Form 2` has proof in slot 0 and conclusion in slot 1.
  The verifier is fixed independently of the input tape.
* `UpperInput` is `CInput embedding sigmaHat`. Its fields are `tape : Tape`
  and `correct : check .zf tape (X.upper embedding sigmaHat) = true`.
  This is C's single fixed ZF proof. The ZF scan rejects every extra
  scheme row. B does not construct an inhabitant.
* `uniform c` gives `BasicPR (d c)`, the exact list of scheme annotations
  `∀ k, uses (generate c k) = [k+2]` and `generator_PA c : PA (generated c)`.
  `target_PA c : PA (withTarget.certified c)` proves
  `∀ k ∃ d q, outputGraph c k d q ∧ sigmaAt k q ∧ prfAt d q`.
  `dGraph c` projects away q. Its input occupies slot 0. The output graph
  only reads the machine. `dGraph_total` proves totality in PA.
* `finalRows_PA c : PA (withLast.certified c)` also exposes the penultimate
  row and final MP inside PA. `Last.advance` applies the numeral rule
  twice and uses PA equality to recover the literal index k+2.
  `Last.attach_eq` displays the tape equation with distances 1 and 0.
  The proof uses the same numeral for the translated target and the two
  successor steps. The count of annotations above is a Lean theorem.

## How to audit the checker

`prfTE_primitive` reduces the full executable scan to `BasicPR`.
`prfTE_iff`, `prfTE_row` and `prfTE_scheme` give its standard interpretation,
row equation and exact certificate test. `relabel_iff` recovers both the
index k+2 and the conclusion when the certificate alone is varied on the
generated tape. `relabel_ground` gives the equivalence for derivability
on numerals. `scheme_PA` checks a single indexed axiom uniformly.

The formula accepts the full scan, a finite set of verified Horn rules,
or a double MP with a scanned middle proof and checked length and width.
Every route checks the same tape number. `Raw.A.computes` derives ground
computations in PA. Induction on the nine registers verifies the
successor case. `scan_implies_prf` is a PA implication. The converse for
arbitrary PA inputs is not used or claimed.

`Internal.output_eval`, `dGraph_spec` and `sigmaAt_eval` identify the numerical
graphs. `sigmaCode k` codes `translatePlug Laver.Arith.sigma k`, sharing
the numeral under a single existential. `ArithGraph.translate_subst`
proves semantic agreement with inline substitution in a model of the theory.

## Integration and verification

The optional tests use a joint checkout with A `5c7393a`, C `6b9101e`,
D `4e31da4`, F `141878e` and I `b16ddc4`. A supplies `Outer.substituteFixed`.
I's `fixedBackend` is definitionally the pair of
`I.translation I.Translate.ordinary` and `B.prfTE`.
`Integration.onInput c` proves `PA (A.Outer.GraphRun I.fixedBackend (dGraph c))`.
`Integration.throughScan c` checks I's own route to
`PA (A.Outer.Generated I.fixedBackend)`. C's `Direct.assemble` reduces
the fixed input to `Checked Direct.geometry` and `Checked Direct.arithmetic`
at that revision. Both are external. The tests do not prove the full
reflection equivalence.

```bash
lake build LTF.I.Scan LTF.A.SubstituteFixed LTF.A.Generator LTF.B.Graph LTF.B.Target
sed -n 's/^import \(LTF.C.[A-Za-z]*\)$/\1/p' LTF/C/tests/AgainstB.lean.in | xargs lake build
{
  echo 'import LTF.I.Scan'
  echo 'import LTF.B.Target'
  sed -n '/^import /p' LTF/B/tests/AgainstAI.lean.in
  cat LTF/C/tests/{AgainstB,OpenB,Direct}.lean.in LTF/B/tests/AgainstC.lean.in
  sed '/^import /d' LTF/B/tests/AgainstAI.lean.in
  cat LTF/B/tests/AgainstEndpoint.lean.in
} | lake env lean --stdin
```

Lean 4.34.1 passed the clean 83-job build of `316852c`, the tests above,
and the type and dependency checks in `LTF.B.Audit`. The only axioms
reported are `propext`, `Classical.choice` and `Quot.sound`.
