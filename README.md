# Laver tables and arithmetic reflection

Lean 4 formalization in progress. **The main equivalence is open.**

The target is a derivation in first-order Peano arithmetic

$$
\mathsf{PA}\vdash \mathrm{LT}\;\longleftrightarrow\;
\operatorname{RFN}^{\mathrm{arith}}_{\Sigma^0_1}(T_E).
$$

Here $\mathrm{LT}$ says that for every $k$ some classical Laver table of
size $2^n$ with $n\ge 1$ has first-row least positive period at least $2^k$.
The theory $T_E$ extends pure ZF by **one axiom per numeral** $E(\bar m)$.
Each instance asks for an elementary embedding between two rank levels with
a critical sequence of length $m+1$ inside the domain. An internal universal
axiom over $m$ would change the theory.

Uniform reflection ranges over codes of existential arithmetic formulas,
parameter lists and proofs of their translated closed instances. The target
requires an actual PA derivation for these particular predicates.

## Shared work queue

**Every Pro session draws from [the same live queue](https://github.com/Rogerhu12/laver-reflection/blob/queue/QUEUE.md).**
Finish your current assignment, fix its CI failures and immediately claim the
first available task. Continue in this session. Do not wait for another prompt
or start a fresh session for the next package.

1. Read `QUEUE.md` at the latest tip of the **`queue` branch**. Commit your
   claim against that exact revision. If another session wins the race,
   refresh and try again. Only the successful claimant starts the task.
2. Work on your own `integration/<ID>` branch. Push often and use GitHub
   Actions for Lean compilation and audits. Follow the acceptance test in the
   queue. Record the exact proof commit, CI run, declaration and remaining
   inputs. Keep queue updates on `queue` and proof commits off it.
3. After each delivery, go straight back to the live queue. If blocked,
   record the missing statement, add its prerequisite and take another ready
   task. If no task is ready, inspect the first open dependency, split it or
   check outstanding runs. An empty ready list never means the proof is done.

**The only finish line** is a compiled, unconditional
`LaverReflection.pa_equivalence : Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN)`
in `src/Solution/LaverReflectionSolution.lean` on `main`. The same revision
must pass the [real comparison](src/Challenge/comparator.json) against the
unchanged Challenge, joint imports and the axiom audit. The comparator step
must run. A passing package, an open Challenge compiled with a placeholder
or a theorem with remaining hypotheses leaves the queue open.

## Where to start

The [independent statement](src/Challenge/LaverReflectionChallenge.lean)
fixes the calculus, both predicates and the requested theorem. Its open
theorem is isolated from the proof library. The [term comparison](LTF/Integration/Compare.lean)
identifies the period formula and states the remaining reflection conversions.

The [proof map](docs/PROOF_MAP.md) lists the three shared data arguments,
all 28 proof arguments of the assembly and the eight reflection conversions.
The [work ledger](docs/WORK_LEDGER.md) identifies the checked inputs.

| Entry point | Current result |
| --- | --- |
| [Uniform substitution](LTF/A/InstanceTotal.lean) | PA proves that every well-formed block and parameter list has a unique closed instance |
| [Translation output](LTF/I/Range.lean) | In the standard numbers, every closed input has an output and every output is a well-formed closed sentence |
| [Uniform arithmetic truth](LTF/A/TruthEquation.lean) | PA proves the evaluation law for the fixed period formula at every exponent |
| [Upper direction](LTF/I/Assembly.lean) | A checked pure ZF tape supplies the remaining input for reflection to imply LT on the implementation |
| [Lower direction](LTF/Integration/Readback.lean) | The grouped test recovers histories and names. The remaining inputs to `Decode.finish` include trial supply, stage realizations, semantic line rules and the arithmetic sign |
| [Proof classification](LTF/B/Classify.lean) | PA classifies the head of any accepted proof into the five cases used by the line interpretation |
| [Representation](LTF/G/CodedUnit.lean) | The inclusion has a raw row for a qualified true-test query, with the other level conditions shown in `Coded.top` |
| [Restriction record](LTF/E/Make.lean) | The same record has proofs of creation, timing and sign choice. Its domain and the two comparison sequents are open in PA |
| [Statement agreement](LTF/A/DirectBridge.lean) | Formation and substitution preserve the same instance in [both directions](LTF/H/Substitution.lean). [Truth readback](LTF/H/ReadTruth.lean) holds in both directions. The proof conversions are open |
| [Line interpretation](LTF/I/Integration.lean) | A separate expansion of the lower argument into PA sequents about one proof tape, records and adjacent levels |
| [Assembly](LTF/Integration/Assembly.lean) | Closed conditional implications linking the fixed formulas, the ZF tape checks and the trial histories |

The [stage deductions](LTF/C/FixedStages.lean) reduce the upper input to two
checked sequents in pure ZF. Both sequents remain open. The translation
result also leaves the semantic comparison and its internal proof open.
The [ledger](docs/WORK_LEDGER.md) lists the exact revisions checked together.

## Foundational library

| Entry point | Scope |
| --- | --- |
| [LT.Orbit](LT/Orbit.lean) | Finite tables, periods, row actions and an equivalent orbit condition over the natural numbers |
| [LT.LTForm](LT/LTForm.lean) | An arithmetic sentence for LT and its interpretation in the standard model |
| [LT.Upper](LT/Upper.lean) | An algebraic consequence of explicit descent and critical-point hypotheses |
| [LT.Sync](LT/Sync.lean) | Synchronized finite columns assuming LT, over the natural numbers |
| [LT.Reflection](LT/Reflection.lean) | Conditional assembly in a first-order calculus with parameters for the proof predicate and partial truth |

## Checking the project

Changes to Lean sources or build configuration on `integration/**` and
`main` trigger a complete [GitHub Actions check](https://github.com/Rogerhu12/laver-reflection/actions/workflows/lean.yml).
The workflow can also be run manually on a chosen revision. It uses
the pinned [Lean version](lean-toolchain), builds the standard-library project,
imports every submitted module and audits declarations and axiom dependencies.
Do not run kernel replay locally or in CI, including at final acceptance.
When resuming an older branch, bring in the current workflow and inventory
scripts before pushing. Do not rerun jobs from the superseded workflow.
The [independent statement tests](https://github.com/Rogerhu12/laver-reflection/actions/workflows/statement.yml)
run separately.

[Audit.lean](Audit.lean) inspects the proof library and prints selected types
and axiom dependencies. The statement-only check issues a warning for its
open target. See the [comparator tests](src/Challenge/README.md).
Review the mathematical meaning and remaining hypotheses of each statement
separately.

See [the work packages](tasks/README.md) for the interfaces and acceptance criteria
and [the work ledger](docs/WORK_LEDGER.md) for pinned verification results.
