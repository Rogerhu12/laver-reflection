# A2 · Uniform existence of the closed arithmetic instance

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

## Problem

Derive in PA that for every block b and parameter list a, `A.Outer.shape b a` implies the existence of u satisfying `A.Outer.instanceGraph b a u`.

## Acceptance

The result is one closed `Laver.Arith.PA` proof. Both inputs range over internal codes. Include the zero-length prefix and parameter lists, nested bounded quantifiers, and arbitrary numbers of variables. Together with `instance_functional` it gives a unique closed instance for each well-formed input.

## Sources

`LTF/A/Reflection.lean`, `LTF/A/UniqueGraph.lean`, `LTF/A/SubstituteFixed.lean` and `LTF/I/Instance.lean`.
