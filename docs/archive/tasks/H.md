# H · Independent statement of the endpoint

> Historical record from [the original development](../README.md). See the [current proof map](../../PROOF_MAP.md) for the completed results.

## Problem

State a single closed Lean proposition asserting that first-order PA derives the equivalence between LT and uniform arithmetic existential reflection for the pure rank-embedding scheme. Deliver the independent Challenge and the comparator configuration.

## Acceptance

The Challenge uses only the standard library, imports no implementation, and contains concrete definitions of the language, derivability, arithmetic truth for the specified class, translation, finite table periods, ZF and the numeral scheme. No free backend, semantic oracle or hypotheses stand in for these definitions. Use an isolated statement-only Challenge with one marked target and no imports of it from the proof. Include a negative comparison test against a strictly weaker target and report its actual outcome. Keep the actual solution obligation visibly open until proved. Target one module of at most 1,000 lines and 100 KiB. Commit under `src/Challenge/`, including the comparator configuration.

## Sources

The mathematical specification in the repository README, `tasks/README.md`, the public [independent challenge example](https://github.com/Rogerhu12/hecke-seven-eighths/tree/c77efa9237c4635ed61933fbca98722c359c984a/src/Challenge).
