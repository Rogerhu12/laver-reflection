# Verification

[Latest main runs](https://github.com/Rogerhu12/laver-reflection/actions/workflows/lean.yml?query=branch%3Amain) · [Proof map](PROOF_MAP.md) · [Earlier development](archive/README.md)

## How to check a revision

Choose the **Integration** job for the exact commit. The summary lists
the checkout SHA, module and line counts by package, and the result of
each check. The downloadable `lean-audit-<sha>-<attempt>` contains
`inventory.json`, `audited.txt`, `checks.json` and `ledger.md`.
A quick branch build alone does not run all the checks.

| Check | Evidence |
| --- | --- |
| Build | The [pinned Lean toolchain](../lean-toolchain) builds both libraries with the default project settings. |
| Statement | The [challenge](../src/Challenge/README.md) compiles separately from the solution. |
| Joint import | The [inventory script](../ci/audit.py) imports every tracked library module in one environment. |
| Audit | [`Audit.lean`](../Audit.lean) reconciles imports with Git and inspects the axiom dependencies of every safe declaration. |
| Comparator | The [comparison code](../ci/CompareExports.lean) checks the solution against the challenge, including the definitions it uses and its proof axioms. |

The permitted Lean axioms are `propext`, `Classical.choice` and `Quot.sound`.
The independent export comparison applies to `LaverReflection.pa_equivalence`.
The [extension statement](../LTF/Transfer/Statement.lean) separately
specifies the four PA formulas. [`Check.lean`](../LTF/Transfer/Check.lean)
identifies each formula by definitional equality and
[`Main.lean`](../LTF/Transfer/Main.lean) gives the proof at that type.

## Pinned proof revision

[`1fbd0e180`](https://github.com/Rogerhu12/laver-reflection/commit/1fbd0e180485c0f1aedd02dd695f0eac4459e74d)
passed [integration](https://github.com/Rogerhu12/laver-reflection/actions/runs/49541524146)
and [main](https://github.com/Rogerhu12/laver-reflection/actions/runs/49550595869)
on 15 December 2026. The [audit artifact](https://github.com/Rogerhu12/laver-reflection/actions/runs/49550595869/artifacts/16885286731)
records the inventory at that revision.

| Library modules | Source lines | Safe declarations | Theorems |
| ---: | ---: | ---: | ---: |
| 4,575 | 526,814 | 109,293 | 75,606 |

Counts cover `LT.lean`, `LTF.lean` and their subdirectories. The audit
driver, independent challenge and standalone solution are separate.
For a newer revision, use its generated ledger. Earlier milestones include
the [original reflection proof](https://github.com/Rogerhu12/laver-reflection/actions/runs/49494235600)
and the [five mathematical inputs together](https://github.com/Rogerhu12/laver-reflection/actions/runs/49538408747).

## Running the checks

Use the [Lean workflow](../.github/workflows/lean.yml) in GitHub Actions.
A push of Lean sources to `integration/**` or `main` runs the full job.
A manual run on a selected branch also runs the full job. The
[statement workflow](../.github/workflows/statement.yml) exercises
the comparison controls separately. Both workflows call the comparison
library directly. Do not run kernel replay locally or in CI. The legacy
control script and the standalone comparator command invoke a separate
kernel pass.

The [shared Lake cache](https://github.com/Rogerhu12/laver-reflection/releases/tag/lake-cache-1fbd0e180)
provides precompiled library files for the pinned revision. The workflow
checks the SHA-256 manifest, restores branch-specific outputs and runs
Lake against the current sources. Changed inputs trigger a rebuild.
The joint import, audit and comparison still run on the checked commit.
