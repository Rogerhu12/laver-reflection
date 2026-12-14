# EXPORT: independent writer for the fixed period block

The target is a closed `LTF.A.Period.Uniform`, then the literal
`A.Period.Tape c` used by `A.Period.upper`. For each internal exponent k,
the output must contain an independent translation v and a proof e of
the **same original arithmetic instance u**.

## Reused construction library

The nineteen Lean files under `LTF/B/Recode/` are copied from
`ltf/b3@d8d6a52e23f127d5af602c05d02288278c36a503`. That source passed its
historical branch build, not this integration check. Its tape digit
construction, append/join, MP, generalization and internal numeral
production are reused. No old root audit or configuration is copied.

## Exact consumer

`outputEnv k u e v` has slots `(v,u,e,[k],fixed)`.
`ofOutputs` uses `Built.out` and proves the original two-slot writer.
`tapeOfOutputs` and `upperOfOutputs` test the literal A4 consumers.
These three declarations still take `OutputConstruction`; this
construction is an explicit remaining proof obligation, not a completed
writer or a new axiom.

## Constructed parts and remaining inputs

`Logical.logicalRows` constructs the five fixed logical leaf patterns
from their actual Ready rows. Its numeral invariant is definable and
eliminates the original Horn derivation at arbitrary internal indices.
It has no Scan or LogicalRows argument.

`Logical.zfAxioms` constructs the independent rows for every B ZF origin,
including the actual finite separation and replacement bodies.
`Ground.closedRows` follows the real earlier references of a finite B tape
and consumes this closed construction. `Catalogue.generated` then retains
the internally generated proof/conclusion pair on the same trace; its
inputs are GroundRows, SchemeRows and the now constructed LogicalRows.

`SchemeCode.equation` fixes the independent scheme formula at the same
numeral code. `SchemeReader.numeralRows` reads the two numeral rows from
one actual tape. `Translation.written_iff` identifies the constructed
last row with the original five-slot translation relation.

`Synchronized.generated` retains the chosen output and the numeral ticket
from the same trace, at arbitrary internal k. `Translation.instanceWritten`
constructs the translation for the original instance u using its substitution
certificate. `SchemeNumerals.numeralLink` compares the two independently
encoded numeral formulas at that same internal index.

`Scheme.rows` closes the same-index scheme conversion. Its fixed body
implication is a pure ZF Hilbert tree replayed by `Ground.closedRows`;
`SchemeNumeralsBack.numeralLink` also constructs the converse comparison
for the same two internal numeral certificates.

The remaining construction work is the proof connecting the generated
conclusion to the translation. `outputs` and `uniformFrom` expose only
that remaining proof input besides the shared upper tape. The verified
`TRACE.input` is retained from the accepted TRACE parent for the closed
consumer; its theorem still uses only the individual E(k+2) instance.
Standard finite ZF tapes must be compiled by a proved construction;
a successful standard-number test cannot replace internal numeral or
translation proofs. The ordinary, unrestricted implementation recoder is
not needed for this fixed-instance writer.

All new proof files use the default budgets. The independent Challenge
and final target stay unchanged. Only the exact candidate's complete
remote build, joint audit and both kernel replay gates can verify it.
