# Laver tables and arithmetic reflection

The [Lean proof](src/Solution/LaverReflectionSolution.lean) establishes
`LaverReflection.pa_equivalence` with no additional hypotheses.

The result is a derivation in first-order Peano arithmetic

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

## Proof

```lean
theorem LaverReflection.pa_equivalence :
    Laver.Arith.PA (Laver.Arith.Form.iff LaverReflection.LT LaverReflection.RFN)
```

[The closed proof](LTF/TOPQUOT/Proof.lean) supplies the last input of
[TOPBACK.finish](LTF/TOPBACK/Finish.lean). The proof library uses its own
[definitions](LTF/Integration/Compare.lean). The
[independent challenge](src/Challenge/LaverReflectionChallenge.lean) stays
separate so that its statement can be checked against the solution.

| Direction | Argument |
| --- | --- |
| LT implies reflection | [TOPBACK.lower](LTF/TOPBACK/Joint.lean) rules out a failed input using a common model. [IMPORT.lower](LTF/IMPORT/Closed.lean) transports this implication to the independent proof predicate inside PA. |
| Reflection implies LT | [EXPORT.upper](LTF/EXPORT/Assembly.lean) uses the uniform construction of the checked proof tape for the period formula. |

In the lower direction, the interpretation of the embedding instances
and the evaluation of the arithmetic matrix must refer to the same trial.
[The joint selection](LTF/TOPQUOT/JointTrace.lean) first fixes the formula
values, then chooses arithmetic values from trials agreeing on increasingly
long initial segments. [Digit.paired](LTF/DESCENT/ArithmeticJoint.lean)
produces both readings on a single projected model, for every internal
matrix code and assignment bound. This supplies the original rejected
input without changing its proof code. See the [proof map](docs/PROOF_MAP.md)
for the dependency chain.

## Verification

The [main proof run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49494235600)
at [7bc8ad59a](https://github.com/Rogerhu12/laver-reflection/commit/7bc8ad59a7dfe628f805b7a085be74dc5aafe33f) checked the
unconditional library theorem, all imports and the axiom dependencies.
The separate solution file publishes this proof under the required name.

For a revision containing that file, the [integration workflow](.github/workflows/lean.yml)
also compiles the independent challenge and solution separately and
compares their exports. A successful final run records **comparator — success**.
The [comparison](ci/CompareExports.lean) calls Lake's `compareAt` and
`checkAxioms` on the named theorem, its definitions and the permitted
axioms `propext`, `Quot.sound` and `Classical.choice`. The
[control tests](https://github.com/Rogerhu12/laver-reflection/actions/runs/49494641314)
reject a weaker statement, an altered reflection predicate and the open
challenge used as a proof. They also verify a matching control.

Use the workflows on the current branch for checks. Do not run kernel replay
locally or in CI. The standalone `lake comparator` command and the historical
control script invoke a separate kernel pass. The current workflows use the
comparison library directly. The [ledger](docs/WORK_LEDGER.md) explains how
to inspect the inventory and the results for a particular revision.

## Scope and coordination

The theorem concerns the rank-embedding scheme above. The project does
not claim a formalization of the other comparisons or growth estimates
in the manuscript. The [shared queue](https://github.com/Rogerhu12/laver-reflection/blob/queue/QUEUE.md)
records task history and the final verified revision. Its pause instructions
remain in force.

## Foundational library

| Entry point | Scope |
| --- | --- |
| [LT.Orbit](LT/Orbit.lean) | Finite tables, periods, row actions and an equivalent orbit condition over the natural numbers |
| [LT.LTForm](LT/LTForm.lean) | An arithmetic sentence for LT and its interpretation in the standard model |
| [LT.Upper](LT/Upper.lean) | An algebraic consequence of explicit descent and critical-point hypotheses |
| [LT.Sync](LT/Sync.lean) | Synchronized finite columns assuming LT, over the natural numbers |
| [LT.Reflection](LT/Reflection.lean) | Conditional assembly in a first-order calculus with parameters for the proof predicate and partial truth |
