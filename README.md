# Laver tables and arithmetic reflection

[中文](README.zh-CN.md) · [Proof map](docs/PROOF_MAP.md) · [Verification](docs/WORK_LEDGER.md) · [Paper and sources](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/laver-tables)

This repository formalizes a connection between a finite calculation and
the strength of set theories. **Lean checks a derivation in first-order
Peano arithmetic (PA)**. The result compares the periods of classical
Laver tables with uniform arithmetic reflection for two axiom schemes.

Write $p_s$ for the least positive period of the first row of the table
of size $2^s$. The sentence $\mathrm{LT}$ says that for every $k$ there
is an $s\ge 1$ with $p_s\ge 2^k$. The two reflection theorems give

$$
\mathsf{PA} \vdash \mathrm{LT} \longleftrightarrow \mathrm{RFN}^{\mathrm{arith}}_{\Sigma^0_1}(T_E).
$$

$$
\mathsf{PA} \vdash \mathrm{LT} \longleftrightarrow \mathrm{RFN}^{\mathrm{arith}}_{\Sigma^0_1}(T_H).
$$

* $T_E$ extends ZF by an axiom $E(\bar{m})$ for each numeral. It asserts
  the existence of an [elementary embedding between rank levels](LTF/Integration/Compare.lean#L380-L397)
  whose first $m+1$ critical-sequence terms lie in the domain.
* $T_H$ extends ZFC by [one finite huge-cardinal axiom](LTF/HUGE/Measure.lean)
  $H(\bar{n})$ for each positive numeral. The witnessing cardinals may
  vary with $n$.

PA proves that $T_E$, $T_E+\mathrm{AC}$ and $T_H$ have the same
arithmetic consequences. For the two theories with choice, the comparison
holds for [every pure set-theory conclusion](LTF/Transfer/Equivalence.lean).
Both schemes use separate numeral instances. Uniform reflection quantifies
over existential arithmetic formulas, parameter lists and proofs of
their translated instances.

## What the growth bound controls

In $\mathsf{PA}+\mathrm{LT}$ let $q(k)$ be the least $s\ge 1$ with $p_s\ge 2^k$.
For a register program with a proof of totality in any of the three theories,
PA with LT proves termination at every input. There is a **single** $k_0\ge1$
such that for every $k\ge k_0$ and every $x\le k$, some complete halting
record $c$ on input $x$ has output $z$ satisfying

$$
z \lt c \lt q(k)-1.
$$

All successful records on that input give the same output. Taking $x=k$
gives eventual domination. The [bounded-matrix theorem](LTF/Transfer/Growth.lean)
gives the corresponding witness bound with the original parameters.

## Read the Lean statements

The [`LT/`](LT/) library defines the finite tables and the arithmetic
language. The [`LTF/`](LTF/README.md) library builds the reflection,
transfer and growth proofs on these foundations. In a theorem, $\mathrm{LT}$
denotes the [period statement](LT/Orbit.lean#L11) or its
[arithmetic encoding](LTF/Integration/Compare.lean#L71).

| Start with | Declaration | Source |
| --- | --- | --- |
| Original reflection problem | `LaverReflection.pa_equivalence` | [Solution](src/Solution/LaverReflectionSolution.lean) · [Independent statement](src/Challenge/README.md) |
| Arithmetic comparison and reflection | `LTF.Transfer.arithmetic` · `LTF.Transfer.reflection_iff` | [Equivalence](LTF/Transfer/Equivalence.lean) |
| Witness and computation bounds | `LTF.Transfer.boundedWitness` · `LTF.Transfer.totalProgram` | [Growth](LTF/Transfer/Growth.lean) |
| Four conclusions together | `LTF.Transfer.checked` | [Statement](LTF/Transfer/Statement.lean) · [Proof](LTF/Transfer/Main.lean) |
| A source sentence, a matrix or a program number | `LTF.Transfer.fromInputs` | [Applications](LTF/Transfer/Applications.lean) |

The [library entry point](LTF.lean) exposes both proofs. The original
solution gives `LTF.TOPQUOT.proof` the name required by the independent
challenge.

```lean
import LTF

#check LTF.TOPQUOT.proof
#check LTF.Transfer.checked
#check LTF.Transfer.fromInputs
```

## Verification and scope

[Lean 4.34.1](lean-toolchain) · [Main checks](https://github.com/Rogerhu12/laver-reflection/actions/workflows/lean.yml?query=branch%3Amain)
· [Verified proof revision](https://github.com/Rogerhu12/laver-reflection/actions/runs/49555749669)
· [Library guide](LTF/README.md)

The original theorem is compared with the independently compiled challenge.
For the extension, [four definitional equalities](LTF/Transfer/Check.lean)
match the formulas to the [separate statement](LTF/Transfer/Statement.lean).
The [audit](Audit.lean) checks the whole library against the axiom allowlist.

The [five mathematical inputs](LTF/Transfer/Plan.md#five-mathematical-inputs)
determine the scope of this formalization. The paper also discusses
Wholeness theories, further reflection principles and consistency variants.
Those results are outside the scope of this repository.

The [shared queue](https://github.com/Rogerhu12/laver-reflection/blob/queue/QUEUE.md)
is closed and sessions remain paused. Use the [current workflows](docs/WORK_LEDGER.md#running-the-checks)
for verification. Do not run kernel replay locally or in CI.
