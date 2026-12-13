# I · Assembly and comparison

The fixed endpoint is `LTF.I.target`. The proof `LTF.I.assemble` is
conditional. It constructs an actual first-order PA deduction given its
local inputs. It does not establish the equivalence unconditionally.

## Reproduction

Use a disposable checkout of this branch, Lean 4.34.1, with the public
package branches fetched. The sibling directories are deliberately absent
from the branch. A checkout containing only I cannot resolve the imports.

```sh
git fetch origin '+refs/heads/ltf/*:refs/remotes/origin/ltf/*'
git restore -W --source=4d08ff75897a35580ee6fd5adeaf359bf6156c4f LTF/A
git restore -W --source=d6d64f14d995ca44b3490b49b2962e980cf8f45a LTF/B
git restore -W --source=4e31da4deb52384e5aa923712ae9ea2d728f2348 LTF/D
git restore -W --source=141878e32302d799eaa1cc8621a8f860c72b6f52 LTF/F
git restore -W --source=f446665092d9c393814fec4ec3cb6624997dba68 LTF/G
lake build LTF.I.Assembly LTF.I.PeriodPA
printf 'import LTF.I.Assembly\n#check LTF.I.assemble\n#print axioms LTF.I.assemble\n' | lake env lean --stdin
```

The shared base is `817842b`. C and E enter through obligations. Importing
their external theorems would not discharge a PA sequent.

## Fixed formulas and proved adapters

* The fixed backend uses B's `prfTE` in slots (proof, conclusion).
  B proves `prfTE_spec` for the full checker. It includes the scan,
  fixed rules and proof splicing. This is a syntactic update from
  the scan-only endpoint at 9ad56cb. The two standard interpretations
  coincide via `Prf_TE`. No equivalence of the checker formulas in PA
  is assumed. `Scan.generated` uses `B.generator_PA` directly and
  A's `upper_of_generated` already discharges the truth equation.
* `Instance.singleton` proves the existence of the output of the actual
  substitution graph for each fixed one-parameter block. In an arbitrary
  PA model, induction constructs a numeral trace even for a nonstandard
  exponent. Finite bit sets are combined by internal comprehension and
  recursion on the external syntax. `substituteFixed` specializes this to
  the period block. Thus `upperFromZF` requires only `FixedProof`.
* `Upper` projects the conclusion from the same nine-register state.
  A literal instance of the fixed block uses B's packed numeral wrapper.
  `fixedInstance_unique`, `translation_fixed` and `translation_other`
  prove the dispatch. Other blocks use `Translate.program` with the
  low three set-variable names reserved for B's templates.
  `ordinary_spec` proves the arithmetic graph agrees with finite Horn
  derivability. An independent semantic correctness proof for this compiler
  on every well-formed block is outstanding. This is an I audit obligation.
* `datum` instantiates F's Endpoint with D's actual `trial5`.
  `sameSupply` and `sameSentence` are definitional equalities. `trials`
  uses `packTriple`. The trial is the eight-field record with the level
  first. `Trial.hasLevel` projects it in PA. Only witness entries in the
  prefix are bounded. The assignment tail and matrix refer to one list
  in one trial. `Payload.parsed` joins them and `suffixesOfTrace` performs
  induction on the parameter chains.

* `Plan` fixes F's selector, the b+a+1 group count, the two name lists
  and the downward numeral chains. `Plan.convertHeader` is needed because
  the two in A's compiled pair is written as two successors of zero
  while F uses a numeral. The header equality in F's standalone joint
  sample cannot be proved by reduction at these pins. Our proof uses
  PA equality replacement before `Component.boundList`.

## Inputs to the assembly

The plan is a choice of four PA formulas for the auxiliary construction.
One choice serves every argument. These formulas do not occur in the
target. The final prefix fixes a common trial and a numeric list.

| Provider | Proposition | Remaining deduction |
| --- | --- | --- |
| C | FixedProof | Exhibit B.UpperInput, including the pure ZF scan |
| D | Coordinates | Derive dataSentence uniformly in the requested length |
| F | Extend | Merge the next item with the old realization, including failed selection |
| F | Zero | Place zero in each numeral chain |
| F | Move | Advance each recorded value by successor |
| F | Tail | Identify final values with the original parameter suffix |
| F | Matrix | Read the selected bounded matrix at this valuation |
| F | Names | Read each requested witness in this list with eligibility evidence |
| F | Initial | Turn that evidence into a strict bound by this trial's level |

F's model readback, E's finite two-input qualification and G's quotient
representation do not directly yield these PA sequents. No existence of
a ZF model is an input.

## Independent check of H at 62c0bd4

The historical H sentence tests every positive shift below the bound
by exhibiting two differing entries at cyclic distance j. The shared
certificate just tests that entry j in row one is nonzero.

* `Tables.columnPA` proves the local biconditional in PA for **every**
  valid table with d > 1 and j < d. Digit uniqueness follows by two
  quotient comparisons. A definable induction along the row gives
  the zero row, then descending induction shows every nonzero entry
  in row a exceeds a. Left distributivity makes a * 0 idempotent, hence
  zero. A second row induction propagates equality at columns zero
  and j through wraparound. In the other direction columns zero and j
  themselves exhibit the disagreement.
* `Tables.periodPA` is an unconditional PA proof for the two closed LT
  sentences. It uses A's completeness theorem with arbitrary PA models.
  The external checks in `Period` play no role in the deduction.
* `Bridge.inc` maps terms, simultaneous substitutions, axioms, open
  deductions and closed PA proofs in both directions. It identifies
  the cyclic formula with the historical H syntax by reduction.
  `transport_goal r` transfers either proof of the equivalence when
  the right side is exactly the translated r. H at this revision did
  not yet specify the full reflection predicate.

Run separately from the proof library in the same disposable checkout.

```sh
lake build LTF.I.PeriodPA
{
  echo 'import LTF.I.PeriodPA'
  git show 62c0bd4d0450059362a87c371fa76151c5a97888:src/Challenge/LaverReflectionChallenge.lean | sed '/^import /d'
  cat LTF/I/Bridge.inc
  echo '#print axioms LTF.I.Tables.columnPA'
  echo '#print axioms LTF.I.Bridge.transport_goal'
} | lake env lean --stdin
```

## Updated H at 73c6c48

This revision uses the shared names and a first-return sentence.
`Direct.first_return` verifies the LT syntax by reduction. The test below
takes only H's sentence builders, resolving their names in the shared PA
library. It omits H's own copy of the calculus and the open theorem.

```sh
{
  echo 'import LTF.I.Endpoint'
  echo 'import LTF.A.Henkin'
  git show 73c6c4875bb8369c0c2b18e4beabeacb032fb6e0:src/Challenge/LaverReflectionChallenge.lean | sed -n '129,607p'
  echo 'end LaverReflection'
  cat LTF/I/Direct.inc
  echo '#print axioms LTF.I.Direct.first_return'
  echo '#print axioms LTF.I.Direct.target_iff'
} | lake env lean --stdin
```

`Direct.compare` reduces PA equivalence of the reflection predicates
to four separate sequents in each direction. `Formation` transports
well-formedness. `Substitution` keeps the closed instance. `Recode`
allows a different translated conclusion and proof tape with that
same instance. `ReadTruth` returns truth in the opposite direction.
These eight comparison inputs are open. They are independent of the
inputs to `assemble`. In particular H defines formation by successful
substitution, and the two tape formats have different row checks.
