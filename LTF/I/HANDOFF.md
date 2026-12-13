# I · Assembly and comparison

The fixed endpoint is `LTF.I.target`. The main theorem `LTF.I.assembleAll` is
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
git restore -W --source=196b996211d83eb4fb64edeb61ea072f7ec2272a LTF/E
git restore -W --source=141878e32302d799eaa1cc8621a8f860c72b6f52 LTF/F
git restore -W --source=f446665092d9c393814fec4ec3cb6624997dba68 LTF/G
lake build LTF.I.Audit
lake env lean LTF/I/Audit.lean
```

The shared base is `817842b`. C enters through B's exact tape type.
The earlier F `24bdb5c` supplies Endpoint and Triple. The pin above
adds selection, component bounds and prefix valuation. E is used for
the exact index calculations and G for deductions in the shared PA.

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

## Inputs to the short assembly

`assemble` takes the following inputs. The plan is a choice of four PA formulas for the auxiliary construction.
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

## Detailed assembly with individual line cases

`assembleAll` replaces just the `Matrix` row above. It retains the other
eight inputs, with the same providers, and adds the 20 sequents below.
These are names of propositions in `Dispatch`, `Record`, `Adjacent`
and `Integration`. Every proof has to work for one common choice of

* `r : Lines.Reading`, the plan, bottom satisfaction predicate on set
  sentences and the interpretation of the selected scheme at a level
* `q : Query 8`, the arithmetic tests for a single two-input record
* `a : Levels`, the two well-foundedness predicates, copy graph, raw
  membership and simulation at the adjacent levels

These choices of auxiliary syntax are still to be supplied. They cannot
alter translation, verification, the three outer inputs or partial truth.
The new sequents are under `Plan.localCtx` or its extensions. This context
contains the selected assignment, the final trial and the accepted triple.
It does not contain LT or the family of failures.

| Provider | Proposition | Remaining deduction |
| --- | --- | --- |
| B | Lines.Classify | Every tape with a checked conclusion has one of the five head shapes in PA |
| G | Logical | Interpret the seven logical origins |
| G | ZF | Interpret a ZF axiom row |
| E | Make | Construct one record before k, x and y |
| E | Time | Supply the horizon and actual qualification at the answer column |
| E | Domain | Supply the low inputs, range and synchronized gate |
| E | Decision | Produce the opposite sign when the positive guard fails |
| E | Forward | Exclude a refusal in the presence of the positive guard |
| E | Reverse | Exclude the opposite guard when the record is read |
| G | Unit | Represent the raw image of the inclusion |
| G | Trim | Cut a raw row by upper well-foundedness |
| G | WellFounded | Infer well-foundedness from all raw members |
| G | Inclusion | Preserve and reflect well-foundedness along the copy graph |
| G | Invariant | Transport quotient membership along simulation of the container |
| G | Top | Construct this numbered instance at m+3 using the record and representation |
| G | Back | Transfer it one level down |
| G | Base | Interpret the scheme row from the bottom instance |
| G | Apply | Validate an MP row from earlier suffixes |
| G | Generalize | Validate generalization from earlier suffixes |
| F | Read | Recover the bounded matrix from the interpreted translation on the same list |

The checked tape is stored newest row first. `Lines.valid` ranges over
its actual suffixes and `Code.below` orders their codes. `Lines.base`
and `append` supply the induction steps for G's `Lines.allLines`.
Only a checked, active suffix with tag 8 binds the index m. The scheme
proof uses G's `descend` with that index, never a universal embedding axiom.
`Lines.conclude` specializes to the original tape at drop zero and keeps
both translation witnesses. `Instruction.classify` audits the five shapes
on ordinary tape codes. It does not supply `Lines.Classify`.

`Query.qualify` fixes Z before checking the two inputs and compares
the reading at E's answer index with the guard at k+1. `Levels.represent`
constructs the raw row and the quotient range for every equivalent
representative. The actual PA formulas for these finite operations and
the satisfaction predicates remain inputs. E's `fixed_record` and G's
external `represent` cannot be substituted for the required deductions.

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

## Further tests with C and F

These separate adapters use definitions supplied in other packages'
integration tests. They are outside the regular module graph.
Use the disposable joint checkout above for both tests.

```sh
git restore -W --source=6b9101e7f5ed9cf47009b0a487f6d08f0f20c58d LTF/C
lake build LTF.I.Assembly $(awk '/^import LTF.C/{print $2}' LTF/C/tests/AgainstB.lean.in)
{
  echo 'import LTF.I.Assembly'
  cat LTF/C/tests/AgainstB.lean.in LTF/C/tests/OpenB.lean.in LTF/C/tests/Direct.lean.in LTF/I/Input.inc
  echo '#print axioms LTF.I.Input.assembled'
} | lake env lean --stdin

git restore -W --source=3501b1335dc94bf39bf8cd2cf043aab2e048fae3 LTF/F
lake build LTF.I.Assembly LTF.F.Spine LTF.F.Paths LTF.F.Marks
{
  echo 'import LTF.I.Assembly'
  cat LTF/F/Joint.lean.in LTF/I/Decode.inc
  echo '#print axioms LTF.I.Histories.fromTests'
} | lake env lean --stdin
```

`Input.tape` builds the single fixed tape via C's `Direct.assemble`.
`Input.assembled` thus replaces the C row of the short assembly by
two C obligations, `Input.Geometry` and `Input.Arithmetic`. Both
require checked pure ZF derivations of specific formulas.

`Histories.fromTests` fixes the selector's cell and qualification
formulas from F. Choose one item formula in five slots and one test
in eight slots. It retains C's `FixedProof` and D's `Coordinates`
and replaces the seven F inputs by the following five, all from F.

| Proposition | Remaining work |
| --- | --- |
| Extend | Merge realizations for this particular plan |
| Decode.Histories | Realize the chains for the common parameter and witness lists |
| Decode.Eligible | Bound the prefix entries by the trial level |
| Decode.Roots | Mark the same bounded matrix and valuation in both masks |
| Decode.Steps | Check the marked evaluation rules in these masks |

The last four requirements quantify over arbitrary PA models.
The obligation to obtain the marks and step checks from the trial
still requires the interpretation work. The detailed line-by-line
route in `assembleAll` splits this part of the problem differently.
