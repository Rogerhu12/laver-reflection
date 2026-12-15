# C2 · A checked pure ZF derivation for the geometric input

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

## Problem

Construct an inhabitant of `LTF.C.Hilbert.Checked LTF.C.Hilbert.Direct.segmentInput`.

## Acceptance

The tape and the equation checking it are closed. `Direct.withTail` must accept the result unchanged as its first argument. Every geometric inference is justified in the stated pure ZF calculus, with the exact bound witnesses of the embedding formula.

## Sources

`LTF/Integration/FixedTape.lean`, `LTF/C/ChainTail.lean`, `LTF/C/RankStep.lean`, `LTF/C/LocalProduct.lean`.
