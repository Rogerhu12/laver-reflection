# I4 · Recover checked references to the earlier lines

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

## Problem

For a checked internal tape with an active modus ponens or generalization instruction, recover the actual earlier lines used by the instruction in the same tape.

## Acceptance

Derive two empty-context PA sequents or prove their equivalent uniform implications in every PA model and convert them to sequents. In each case retain the original suffix and its checked conclusion. Produce earlier checked suffixes of the original proof, a strict decrease in each suffix code and the corresponding formulas under the actual coding. For modus ponens the antecedent and implication must share the same premise code. For generalization identify the binder and the premise. Test that the earlier lines can be used with the prior hypothesis in `Lines.Reading.context`. Account for all branches of `B.prfAt`. If a branch loses information needed for a suffix, give the precise missing implication and a checked alternative that retains the same proof predicate.

## Sources

`LTF/B/Predicate.lean`, `LTF/B/Classify.lean`, `LTF/I/Cases.lean`, `LTF/I/Lines.lean`, `LTF/I/Dispatch.lean`, `LTF/G/PA.lean`.
