# Work ledger

## Scope

The only target is the PA equivalence for the pure rank-embedding scheme.
Choice, Wholeness, forcing, large-cardinal comparisons and quantitative
growth bounds are outside this project. The denominator below counts only
the submitted files in one snapshot. It is not a percentage of the proof.

## Local review on 2026-12-13

The shared baseline `56dd896` built with Lean 4.34.1. Both module trees
passed kernel replay. The shared root also passed a fresh replay.
The following independent branches were overlaid on that baseline for
an additional build. Each revision identifies exactly what was tested.

| Package | Revision | Modules built / present | Source lines | Remaining in this build |
| --- | --- | ---: | ---: | --- |
| [A](../tasks/A.md) | `4bfd800c3117` | 22 / 22 | 3748 | None |
| [B](../tasks/B.md) | `f8e9b8b7d5eb` | 18 / 18 | 3208 | None |
| [C](../tasks/C.md) | `0ca6b45d17b2` | 21 / 21 | 2874 | None |
| [D](../tasks/D.md) | `38a8b5174061` | 5 / 5 | 607 | None |
| [E](../tasks/E.md) | `95911de40b51` | 6 / 6 | 713 | None |
| [F](../tasks/F.md) | `2bf2cbe622a0` | 4 / 7 | 1217 | Short, Signs, Readback |
| [G](../tasks/G.md) | `55ac2a930d6d` | 3 / 3 | 350 | None |
| Total | | **79 / 82** | **12,717** | **3** |

The full import remains unverified for this snapshot. D's external
`LT_trial` builds after correcting a tactic dependency. F's old
`Conditions` errors are fixed. The remaining failures are an arithmetic
goal in `Short` and substitution under a binder in `Signs`.

## Mathematical acceptance

The current C result uses an ambient universe. The consumer needs a
fixed syntactic ZF derivation. The D result constructs trials over the
standard naturals. The consumer needs the corresponding coded supply
theorem in PA. The statement of the uniform reflection predicate must
have a concrete translation and a concrete proof checker. The independent
[statement](../tasks/H.md) and [assembly](../tasks/I.md) are open.

Record future updates by revision and report unbuilt modules and
outstanding proof obligations separately.
