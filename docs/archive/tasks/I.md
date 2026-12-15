# I · Assemble the reflection equivalence

> Historical record from [the original development](../README.md). See the [current proof map](../../PROOF_MAP.md) for the completed results.

## Problem

Write one mechanically checked assembly of the actual PA target using the statements needed from A through G.

## Acceptance

Deliver a compilable module under `LTF/I/` and its dependency list. Each remaining input is one independently named precise proposition over the same concrete objects, with one provider. Account for the actual three-variable formula of A, the coded checker of B and the trial and readback statements. Separate the open leaves from the proved assembly. A parameter subsuming a direction of the final equivalence, an arbitrary backend, or truth in the standard model cannot close the blueprint. Identify incompatible interfaces explicitly.

## Sources

`LTF/A/Reflection.lean` on `ltf/a`, `LTF/B/Concrete.lean` on `ltf/b`, `LTF/F/Three.lean` on `ltf/f`, and the other listed package statements. [Example of a checked assembly](https://github.com/Rogerhu12/hecke-seven-eighths/tree/c77efa9237c4635ed61933fbca98722c359c984a/src/HeckeSkeleton/Moments/MOM_ENGINE_STEP_V2).
