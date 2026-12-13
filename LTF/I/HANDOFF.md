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
git restore -W --source=088f0ac927da5ae3a3c3ecd4427a4b2b9599898d LTF/A
git restore -W --source=c3012beca17f64f3206b4e3706e7108da51bed19 LTF/B
git restore -W --source=4e31da4deb52384e5aa923712ae9ea2d728f2348 LTF/D
git restore -W --source=24bdb5c368b637c70c776141636ebbf0139fa455 LTF/F
git restore -W --source=f446665092d9c393814fec4ec3cb6624997dba68 LTF/G
lake build LTF.I.Assembly LTF.I.Period
printf 'import LTF.I.Assembly\n#check LTF.I.assemble\n#print axioms LTF.I.assemble\n' | lake env lean --stdin
```

The shared base is `817842b`. C and E enter through obligations. Importing
their external theorems would not discharge a PA sequent.

## Fixed formulas and proved adapters

* The backend is fixed before taking any input. It uses B's unrestricted
  `scanForm` in slots (proof, conclusion). The catalogue in
  `Replay.certified` is used only in the generator. `verifier` checks all
  tapes in the standard model. `scan_packet_eval` is the semantic counterpart
  of the remaining symbolic scanner proof.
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

## Inputs to the assembly

The schedule is a choice of four auxiliary formulas and a chain for
F's finite construction. Its primitives are not in the target. A single
choice must serve every argument. There is no per-numeral family of proofs.

| Provider | Proposition | Remaining deduction |
| --- | --- | --- |
| C | FixedProof | Exhibit B.UpperInput, including the pure ZF scan |
| A | TwoDrops | Drop exactly two witness fields |
| A | MatrixTruth | Interpret the bounded period matrix on the open assignment |
| A | SubstituteFixed | Construct the closed instance code for arbitrary k |
| B | CertifiedScan | Convert the generated pair and its Horn certificate to scanForm in PA |
| D | Coordinates | Derive dataSentence uniformly in the requested length |
| F | Length | Obtain a sufficient prefix length |
| F | Items | Provide each scheduled item |
| F | Start | Start a simultaneous prefix at length zero |
| F | Extend | Merge the next item with the previous realization |
| F | ReadList | Produce a shared valuation at a full prefix |
| F | Small | Bound each witness by the very same level |
| F | Zero | Place zero in each numeral chain |
| F | Down | Restrict active parameter chains to predecessors |
| F | Move | Advance each recorded value by successor |
| F | Tail | Identify the final values with the original parameter suffix |
| F | Matrix | Read the selected bounded matrix at this valuation |

F's external readback theorem quantifies over semantic structures.
E's two-input qualification and G's adjacent-level representation are also
external. The open PA interpretations of those results must be coordinated
with the same schedule. No existence of a model is an input to this proof.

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
