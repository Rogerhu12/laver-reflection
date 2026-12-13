# D · Finite trials

Use Lean 4.34.1 and the repository's LT modules. All declarations below are in
`LTF.D`. No dependencies on other work packages.

## Supply interface

Use `LTF.D.Emit`, namespace `LTF.D.Internal.Supply`. The open target is
`Laver.Arith.PA supply`, i.e. LT implies ∀ k ∃ z, trial(z,k) where the
required length is k+1. The matrix is concrete. It checks the table,
the base orbit of row 1, every edge and action, both cells and admission.
The eight fields of z are s, H, table, base column, P, path, c and d.
The first field gives the level for witness bounds. Columns use base s,
paths use base s^(H+1), cells and the outer record use cons lists.
This layout is distinct from the preliminary all-list model in Code.

The two F types were checked against revision 3501b1335dc9.

* Set `LTF.F.Internal.Window.admitsZero` to `trial3 : Form 3`.
  `supply3` then matches Window.supply (z, k, instance).
* Set `LTF.F.Internal.Triple.trial` to `trial5 : Form 5`.
  `supply5` then matches Triple.supply (z, k, proof, assignment, formula).
* `forWindow` and `forTriple` derive the two implications from supply
  inside PA. The additional parameters do not enter the checker.
  `projectSupply` derives supply from raw, an explicit **open** arithmetic
  sentence about synchronized columns and two source bands. None of
  these implications alone establishes supply.
* `packTrial : PA (.imp dataSentence supply)` removes the need to supply z
  or its field equation. `dataSentence` requests 31 numeric fields under
  a single universal length quantifier assuming LT. `packAtLength` builds
  z by substitution, then introduces the output binder outside the field
  binders. `packWindow` and `packTriple` target the two consumer signatures.
  The remaining D goal is `PA dataSentence`. This is a proof obligation
  internal to D.

## Natural-number theorems

* `ladder_pair` takes `6 ≤ H` and a `Laver.Columns.Ladder s H len B P C`.
  Its result is `PairAt s (B H) P (mainPath C 0) (firstCell C) (secondCell C)`.
  The marks use columns 1 and 5, the six-coordinate arrays use 2 and 6.
  Both qualification rows target 9 at index 5. Fixation is strictly below
  the mark. In particular the mark itself moves. See `PairAt.range`,
  `EligibleBy.range` and `Trial.moveRange` for the nonsaturation bounds.
* `e_lt_iff` identifies the minimum test with a short walk, for t ≤ s.
  `e_zero` proves `e s H B 0 = B (H-1)` from `Good s H B`.
* `LT_trial_at` uses `Laver.Columns.LT_synchronous`. Given `Laver.LT`,
  `1 ≤ len`, `6 ≤ H` and `len ≤ H` it returns a level, P and a ladder array
  giving the trial with orbit row 1 and `Admits s H 1 (mainPath C) 0`.
  `LT_trial` chooses H = max 6 len.
* `Code.LT_code` has the same four inputs as `LT_trial_at` and returns
  `∃ z, Code.Valid H len z`. The five fields are s, P, path, c, d. A path
  stores len+1 columns of H+1 coordinates, and a cell stores its mark and
  six coordinates. Lists use zero and 2^head (2 tail + 1). The reconstructed
  path repeats the last coordinate after H. Only the indicated prefixes
  matter. Validity checks the decoded data without requiring canonical padding.

## Syntactic derivations

`Internal.zeroProof : Laver.Arith.PA Internal.zeroSentence` proves universally
that b < top < t implies existence of a least endpoint for the zero-step
relation x = b, strictly below t. `Internal.restrictImp` narrows a bounded
universal test to indices below base+1 given base < the original bound.

`Internal.ltPower : Laver.Arith.PA Internal.powerSentence` starts with the
actual `ltSentence`. For every t it requests the certificate for t+1 and
extracts the negative zero test at column 2^t of row 1. This uses induction
for positivity of powers and an explicit existential elimination rule.
`Internal.ltInside : Laver.Arith.PA Internal.insideSentence` additionally
extracts a table with tableOK, 2^t < 2^s and a nonzero cell witness below
2^s at (1,2^t). `Internal.boundary` locates a true-to-false step by
induction. Applied to divisibility by powers of two, it gives
`Internal.valueProof`, a valuation strictly below s for every nonzero
residue below 2^s. `Internal.ltAction : Laver.Arith.PA Internal.actionSentence`
uses this in the very table obtained for t to give ∀ t ∃ s M,
tableOK(s,M) ∧ ∃ y, actionF(s,M,1,t,y). This is a one-step action. A
sequence of steps needs control in one common table.

`Internal.ltSegment : Laver.Arith.PA Internal.segmentSentence` puts
the level and table outside the whole requested input segment. Its
conclusion under LT reads ∀ k ∃ s M, tableOK(s,M) ∧ ∀ i < k+1 ∃ y,
actionF(s,M,1,i,y). `narrowCert` lowers the threshold in that very
certificate. The output y is strictly below s and can still exceed k,
so iteration requires an additional argument.

`Internal.stabilityProof : Laver.Arith.PA Internal.stabilitySentence`
transfers the unsaturated valuation y of z at s to z + 2^s u at S > s.
Its proof uses additive cancellation and the two cases for the quotient
comparison, including equality. The application to table
entries is the transfer theorem below.

`Internal.sixthProof : Laver.Arith.PA Internal.sixthSentence` specializes
the bounded family of row witnesses at 5. `Internal.Window.proof` is a PA
derivation of `Internal.Window.sentence`. Its 28 universally quantified slots
are specified by `Window.slots`. It uses source columns as base-s digit
blocks, with the six digits tied to each block by `readF`. The table is the
original arithmetic certificate in base 2^s+1. `actionF` requires both
arguments below s and tests exact 2-adic valuation of the looked-up value.
See `action_eval`, `fixes_eval`, `witnesses_eval` and `eligible_eval`
for their standard interpretations.

`Window.input` asks for two bands of coordinates with the endpoint
separations, the indexed edge witnesses to T, the jump on the two source
blocks, and B's two final coordinates in order. `Window.result` and its
existential packaging give two seven-entry cell codes, strict order,
eligibility, restricted transport and zero admission. This is a local
implication. It does not produce those inputs from LT.

`Internal.uniquenessProof` treats arbitrary table codes. Two cell
readings at the same address coincide by two uses of Euclidean division
uniqueness. `Internal.Step.proof` identifies three independent cell
readings with the existential witnesses of the distributive law.
`Internal.Step.nextProof` uses the successor rule, including wrap at d,
to give a common value below d for a*(b+1) and (a*b)*(a+1).

For a valid table of modulus d with 1 < d, `Internal.Step.zeroRowProof`
asserts 0*b = b for every b < d. `Internal.cyclicBelow` handles the
wrap from the last column. `Internal.downward` derives descending
induction over all rows. `Internal.Step.riseProof` gives, at each
address below d, a reading x < d with x ≠ 0 → a < x. `tableRise`
applies this implication to any supplied reading. `zeroColumnProof`
derives a*0 = 0, since a nonzero x = a*0 would force x*(a+1) = a+1.
`firstProjectionProof` states compatibility at column 1 between
valid tables of moduli d and D when 1 < d and d divides D. Its
`residue d A a` means ∃ q, A = a + d*q. The row addresses a, A
and the smaller reading u have explicit bounds.

In `Internal.Projection`, `proof : PA sentence` derives the entire
paired table relation from `ground` (two valid codes, both moduli
larger than one, d divides D). `project` then compares arbitrary readings
at related addresses. `transferProof : PA transferSentence` specializes
to powers of two and gives, inside PA, s < S → tableOK(s,M) →
tableOK(S,N) → actionF(s,M,1,x,y) → actionF(S,N,1,x,y). No other
connection between M and N is assumed. `extensionProof : PA extensionSentence`
uses LT to choose S > s and a table N with actions defined at every
index ≤ s, preserving every unsaturated action of row 1 in every
valid old table of level s.

In `Internal.Block`, `readAppended` gives the new reading y at j in
z + d^j*y when z < d^j and y < d. `appendBound` gives the strict
bound d^(j+1). `proof : PA sentence` preserves all readings below
j for arbitrary y and positive base d. The quotient in the bounded
digit test is checked against the new code.

The natural-number construction is separate from a PA proof. The
remaining action laws, orbit iteration, construction of a coded synchronous
ladder and full trial verification from `Laver.Arith.ltSentence` remain open.

## Checks

Run in a clean checkout:

```sh
lake build LTF.D.Check
lake env lean LTF/D/Check.lean
lake build
lake env leanchecker --verbose LT LTF
```

The joint build and declaration audit at main 54319ed covered all 19
D modules of a863cb39234f, including both corrected row-slot evaluations.
At cbb2fad1f4ab the branch build (run 49090780049) used Lean 4.34.1
with no restored cache. All 45 Lake jobs passed, including the checks
in LTF.D.Check. The printed dependencies of LT_trial are propext,
Classical.choice and Quot.sound. The printed PA results through
stabilityProof use only propext and Quot.sound or a subset. The branch
workflow does not run separate replay or a standalone invocation of
Check.lean. Subsequent changes require another build.
