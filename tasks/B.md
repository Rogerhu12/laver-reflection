# B · The arithmetic verification predicate

## Problem

Give the concrete object-language formula `prfTE : Laver.Arith.Form 2` for the check of proof d with conclusion q.

## Acceptance

Slot 0 is d and slot 1 is q. Prove the defining equations against the concrete checker, including the row for one numeral instance and its certificate. Supply the PA derivations required to check generated tapes, with the precise input of the fixed ZF derivation stated separately.

## Sources

`LTF/B/Concrete.lean`, `LTF/B/Generator.lean` on `ltf/b`. See `LTF/A/Reflection.lean` on `ltf/a` for the consuming signature.
