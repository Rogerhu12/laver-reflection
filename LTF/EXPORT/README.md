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

The construction work is split into actual independent logical rows,
the same-index scheme bridge, and the translation of the fixed instance.
Standard finite ZF tapes must be compiled by a proved construction;
a successful standard-number test cannot replace internal numeral or
translation proofs. The ordinary, unrestricted implementation recoder is
not needed for this fixed-instance writer.

All new proof files use the default budgets. The independent Challenge
and final target stay unchanged. Only the exact candidate's complete
remote build, joint audit and both kernel replay gates can verify it.
