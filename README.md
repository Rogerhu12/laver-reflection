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

## Where to start

The [independent statement](src/Challenge/LaverReflectionChallenge.lean)
fixes the calculus, both predicates and the requested theorem. Its open
theorem is isolated from the proof library. The [term comparison](LTF/Integration/Compare.lean)
identifies the period formula and states the remaining reflection conversions.

The following are the concrete proof interfaces.

| Entry point | Current result |
| --- | --- |
| [Uniform arithmetic truth](LTF/A/TruthEquation.lean) | PA proves the evaluation law for the fixed period formula at every exponent |
| [Upper direction](LTF/I/Assembly.lean) | A checked pure ZF tape supplies the remaining input for reflection to imply LT on the implementation |
| [Lower direction](LTF/Integration/Readback.lean) | A trial, a selection rule and explicit history, eligibility and matrix checks imply the implementation's reflection sentence |
| [Line interpretation](LTF/I/Integration.lean) | A separate expansion of the lower argument into PA sequents about one proof tape, records and adjacent levels |
| [Assembly](LTF/Integration/Assembly.lean) | Closed conditional implications linking the fixed formulas, the ZF tape checks and the trial histories |

The remaining inputs of these theorems are substantive proof obligations.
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

Install the version of Lean specified in [lean-toolchain](lean-toolchain).
The initial project uses Lean's standard library only.

```sh
lake build
lake env lean Audit.lean
lake env lean src/Challenge/LaverReflectionChallenge.lean
lake env leanchecker --verbose LT LTF
lake env leanchecker --fresh LTF
```

[Audit.lean](Audit.lean) inspects the proof library and prints selected types
and axiom dependencies. The statement-only check issues a warning for its
open target. See the [comparator tests](src/Challenge/README.md).
Kernel replay checks the compiled declarations. The mathematical meaning and
remaining hypotheses of each statement need separate review.

See [the work packages](tasks/README.md) for the interfaces and acceptance criteria
and [the work ledger](docs/WORK_LEDGER.md) for pinned verification results.
