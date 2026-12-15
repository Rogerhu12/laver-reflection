# B2 · Classify the head of a checked proof

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

## Problem

In the shared arithmetic calculus prove `LTF.I.Lines.Classify` for the actual `LTF.B.prfTE` checker.

## Acceptance

The term has exactly the declared type with the empty context. Every accepted proof encoding is covered, including the fixed and spliced cases. The conclusion gives one of the five syntactic cases on the very tape appearing in the premise.

## Sources

`LTF/I/Dispatch.lean`, `LTF/I/Cases.lean`, `LTF/B/Graph.lean`, `LTF/B/Generator.lean`.
