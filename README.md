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

## What the initial library contains

| Entry point | Scope |
| --- | --- |
| [LT.Orbit](LT/Orbit.lean) | Finite tables, periods, row actions and an equivalent orbit condition over the natural numbers |
| [LT.LTForm](LT/LTForm.lean) | An arithmetic sentence for LT and its interpretation in the standard model |
| [LT.Upper](LT/Upper.lean) | An algebraic consequence of explicit descent and critical-point hypotheses |
| [LT.Sync](LT/Sync.lean) | Synchronized finite columns assuming LT, over the natural numbers |
| [LT.Reflection](LT/Reflection.lean) | Conditional assembly in a first-order calculus with parameters for the proof predicate and partial truth |

Three substantial steps still need formal proofs. They are the concrete
arithmetization, the uniform proof generator for the upper direction and
the finite witness argument for the reverse direction. The standard-model
lemmas and conditional assembly do not discharge these obligations.

## Checking the project

Install the version of Lean specified in [lean-toolchain](lean-toolchain).
The initial project uses Lean's standard library only.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker --verbose LT LTF
lake env leanchecker --fresh LTF
```

[Audit.lean](Audit.lean) prints selected types and axiom dependencies.
Kernel replay checks the compiled declarations. The mathematical meaning and
remaining hypotheses of each statement need separate review.

See [the work packages](tasks/README.md) for the interfaces and acceptance criteria
and [the work ledger](docs/WORK_LEDGER.md) for pinned verification results.
