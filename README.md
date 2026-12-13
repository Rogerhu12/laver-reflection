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

## Continue the proof in one Pro session

**Keep working in the same session until the independent theorem is proved.**
The Pro working on [H6](https://github.com/Rogerhu12/laver-reflection/blob/integration/H6/tasks/next/H6.md)
owns the next steps below. Existing contributors should finish their current
packages and fix their own CI failures. Leave follow-up work to the continuing
session. Do not start another session for each lemma, review or integration.

At each checkpoint, reread [this section on main](https://github.com/Rogerhu12/laver-reflection#continue-the-proof-in-one-pro-session)
and inspect the actual commits. A passing check, a counterexample, a blueprint
or a conditional theorem is a checkpoint. **Pick up the next open obligation
immediately, without waiting for a new prompt.**

1. **Repair the adjacent levels.** [LW](https://github.com/Rogerhu12/laver-reflection/blob/84cacc77f86c60b369c62f316a0b268e1728d861/LTF/LW/Obstruction.lean#L50-L61)
   and [LV](https://github.com/Rogerhu12/laver-reflection/blob/09e375969fdb9abbca1de817606ffa7152fdfa75/LTF/LV/Invariant.lean#L36-L55)
   prove that the old `a.sim` is empty. Use one corrected interpretation
   throughout. Test reflexivity, actual membership and the order required
   at the top level on inhabited data. Recheck the timing, the restriction
   record, the line rules and the arithmetic readout on that interpretation.
   Change internal definitions when necessary and carry the change through
   to the consumer.
2. **Reuse checked work as you go.** While CI runs or a dependency is open,
   take the next independent package below. Start from current `main`, skip
   work already present and integrate one package per branch under
   `integration/`. Preserve the last passing commit. Base the next package on
   that commit so the accepted revisions can fast-forward in order. If one
   package fails, continue from the last passing base with an independent
   package. Resolve integration conflicts and rerun the full remote checks.
   Leave publication to `main` to the coordinator.
3. **Follow the remaining mathematical dependencies.** Track the exact
   inputs of the [PA endpoint](LTF/Endpoint/Remaining.lean) and
   [its consumers](LTF/H/FromL1.lean). Finish trial supply, coverage and
   the lower implication, then the [pure ZF tapes](tasks/next/U1.md)
   including the old-trace condition, and the [proof conversions](LTF/A/HANDOFF.md).
   Reuse [the matrix proof](LTF/LA7/Audit.lean). For a large step, write
   the intermediate statements and prove their assembly first, then keep
   proving those statements in this session.

### Checked revisions to reuse

These commits passed their own branch checks. Check ancestry and the current
consumer before using each one. A newer passing revision can replace it.

| Area | Starting revisions |
| --- | --- |
| Rank geometry and periods | C2 `cf4bfdf`, C3 `6987c1c`, UG4 `05ca880`, UP1 `727a501` |
| Translation and proof lines | I3 `9e4a0d5`, I4 `8d19c9e`, LA6 `e339290` |
| Record, rows and descent | G3 `7cf72f4`, LG2 `ab22eca`, LD `a6b61bd` |
| Regression tests for the old interpretation | LW `84cacc7`, LV `09e3759` |
| Audit and ledger, checked separately | Q1 `83e69ac` |

Use GitHub Actions for Lean builds and replay. Track each exact commit with
its check result, the declaration it provides, the remaining hypotheses and
the next step in a short package handoff. If the session must end, push the
work and leave the first unfinished statement and its consumer there.

**Finish line.** Supply an unconditional term of type
`Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN)` for the
unchanged [independent statement](src/Challenge/LaverReflectionChallenge.lean).
Check the final solution against the comparator, audit its axioms and replay
the complete library at the same commit, with default heartbeats and no proof
placeholders.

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
imports all submitted modules, audits the declarations and replays the proofs.
The [independent statement tests](https://github.com/Rogerhu12/laver-reflection/actions/workflows/statement.yml)
run separately.

[Audit.lean](Audit.lean) inspects the proof library and prints selected types
and axiom dependencies. The statement-only check issues a warning for its
open target. See the [comparator tests](src/Challenge/README.md).
Kernel replay checks the compiled declarations. The mathematical meaning and
remaining hypotheses of each statement need separate review.

See [the work packages](tasks/README.md) for the interfaces and acceptance criteria
and [the work ledger](docs/WORK_LEDGER.md) for pinned verification results.
