# C3 · The arithmetic output of the orbit argument

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

## Problem

Construct a closed term of type `LTF.C.Hilbert.Checked LTF.C.Hilbert.Direct.readout`. Work under `LTF/C/Readout/`. C2 owns the other input of `Direct.withStages`.

## Acceptance

Derive the required instance of the actual `B.sigmaHat.body` from `Direct.enriched` in the pure ZF checker. Start by checking exactly which induction, orbit and multiplication facts survive `Reduction.discard`. Derive the positive least return period in the object theory, identify the finite table and realize its period inequality using the arithmetic graphs. The result must fill the second argument of `Direct.withStages`. If an implication lacks a needed hypothesis, exhibit the precise failure and test a repair upstream without changing the final sentence.

## Sources

`LTF/Integration/FixedTape.lean`, `LTF/C/FixedStages.lean`, `LTF/C/Reduction.lean`, `LTF/C/Stage.lean`, `LTF/C/Squares.lean`, `LTF/C/NoCycles.lean`, `LTF/B/FinalRows.lean` and `LT/Orbit.lean`.
