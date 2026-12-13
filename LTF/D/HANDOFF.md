# D · Finite trials

Use Lean 4.34.1 and the repository's LT modules. All declarations below are in
`LTF.D`. No dependencies on other work packages.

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

`Internal.sixthProof : Laver.Arith.PA Internal.sixthSentence` specializes
the bounded family of row witnesses at 5. `Internal.Window.proof` is a PA
derivation of `Internal.Window.sentence`. Its 28 universally quantified slots
are specified by `Window.slots`. It uses source columns as base-s digit
blocks, with the six digits tied to each block by `readF`. The table is the
original arithmetic certificate in base 2^s+1. `actionF` requires both
arguments below s and tests exact 2-adic valuation of the looked-up value.
See `action_eval` and `fixes_eval` for their standard interpretations.

`Window.input` asks for two bands of coordinates with the endpoint
separations, the indexed edge witnesses to T, the jump on the two source
blocks, and B's two final coordinates in order. `Window.result` and its
existential packaging give two seven-entry cell codes, strict order,
eligibility, restricted transport and zero admission. This is a local
implication. It does not produce those inputs from LT.

The natural-number construction is separate from a PA proof. Internal
table arithmetic, orbit iteration, construction of a coded synchronous
ladder and full trial verification from `Laver.Arith.ltSentence` remain open.

## Checks

Run in a clean checkout:

```sh
lake build LTF.D.Check
lake env lean LTF/D/Check.lean
lake build
lake env leanchecker --verbose LT LTF
```

At `38a8b51` both non-Std contradiction tactics were replaced and the
path index for the successor column was corrected. The check module
requests types and dependencies. Compilation, printed dependencies and
kernel replay for the current sources are pending verification.
