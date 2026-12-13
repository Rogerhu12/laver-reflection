# D2 · Internal supply of all trial coordinates

## Problem

Derive `Laver.Arith.PA LTF.D.Internal.Supply.dataSentence`.

## Acceptance

The proof has no premises and typechecks as `LTF.I.Coordinates`. The length is quantified inside PA. The coordinates verify both positive cells, the strict displacement conditions and admission of zero at this length. `packTriple` consumes the exact formula.

## Sources

`LTF/D/Emit.lean`, `LTF/D/Step.lean`, `LTF/D/Trial.lean`, `LTF/I/Endpoint.lean`, `LT/Sync.lean`.
