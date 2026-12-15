# H2 · Formation from a successful independent substitution

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

## Problem

Produce `LTF.I.Direct.Formation LTF.I.Direct.independent LTF.I.Direct.implementation` in the shared PA calculus.

## Acceptance

The closed proof works for arbitrary internal block and assignment codes. It converts the successful substitution test of the independent arithmetic formula into the arity and formation test used by the implementation. Use the proof-side definitions and check against `Direct.target_iff`. The independent statement stays isolated.

## Sources

`LTF/Integration/Compare.lean`, `LTF/A/Apply.lean`, `LTF/A/Reflection.lean`, and the definitions in `src/Challenge/LaverReflectionChallenge.lean`.
