# I2 · Totality of the ordinary arithmetic translation

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

## Problem

Show that every well-formed closed arithmetic block has a well-formed closed translation under `LTF.I.Translate.ordinary`.

## Acceptance

Supply a single theorem about the actual translation graph and the syntax checked by B. It covers all closed blocks and tracks binders and temporary variables. The arguments cover all internal codes for claims used as PA deductions. State the semantic scope of the result and the outstanding correctness obligations for `fixedBackend`.

## Sources

`LTF/I/Translate.lean`, `LTF/I/Upper.lean`, `LTF/I/Rules.lean`, `LTF/B/Syntax.lean`.
