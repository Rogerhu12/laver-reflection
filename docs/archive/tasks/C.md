# C · The fixed proof consumed by B

> Historical record from [the original development](../README.md). See the [current proof map](../../PROOF_MAP.md) for the completed results.

## Problem

Supply a closed derivation in pure ZF of the finite critical sequence bound in the precise coding required by `LTF.B.UpperInput`.

## Acceptance

A closed Lean term of the exact input type checks against the actual B verifier. The index shift is k+2 and no embedding axiom is available inside this derivation. A theorem about an external universe with a rank hierarchy is an intermediate result. For a large dependency, itemize the single-lemma obligations and prove their assembly before filling them.

## Sources

`LTF/B/Concrete.lean` and `LTF/B/Generator.lean` on `ltf/b`, `LTF/C/Audit.lean` on `ltf/c`, `LT/Upper.lean`.
