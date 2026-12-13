# D · Supply of trials

## Problem

Derive in PA that LT supplies an encoded trial admitting zero for every positive length.

## Acceptance

Use the concrete finite trial checker, including both strictly separated eligible cells and all range conditions. The length is quantified in PA. State the result for the supply predicate consumed by F. The external `LT_trial` and a code round trip are intermediate results.

## Sources

`LTF/D/Trial.lean`, `LTF/D/Codec.lean` on `ltf/d`, `LT/Sync.lean` and `LTF/F/Uniform.lean` on `ltf/f`.
