# A4 · Use the independent checker on the period block

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

## Problem

Derive the exact independent PA equivalence from the existing lower implementation, the conversion from independent tapes to implementation tapes and the fixed period generator. Identify the weakest remaining conversion needed for the upper direction.

## Acceptance

The resulting assembly must have conclusion `Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN)`. The lower implication covers arbitrary internal blocks, assignments and proofs. For the upper implication use the specific `A.Outer.fixed` with assignment `A.Outer.single k` and B's generated proof. Require conversion only for these outputs, uniformly in the internal exponent. State the remaining tape check at its actual slots. Supply the other fixed-instance deductions from proved lemmas. Keep the independent statement unchanged.

## Sources

`LTF/Integration/Compare.lean`, `LTF/I/Scan.lean`, `LTF/I/Assembly.lean`, `LTF/A/Reflection.lean`, `LTF/A/TruthEquation.lean`, `LTF/H/Formation.lean`, `LTF/H/Substitution.lean`.
