# TOP-2: common-width language and truth tables

Owner: T2-Q. Branch: `integration/TOP-2`. Task: T13–T17.

## Checked inputs

The starting revision is `c28bca64892ab7a1ceb7cb9462b22888b868ab88`.
The root README, live queue, `tasks/next/H6.md`, `tasks/next/L1.md`,
`LTF/L1/Top.lean`, and the H6 rank and table obstructions have been read.
The task was claimed on `queue` in
`28bf2ed1ca4b6da1459caa40718bf0b8791e421d`.

The old concrete H6 interpretation cannot supply the required rank levels
or positive-width full satisfaction sets. Its decoding and graph lemmas
remain useful when their relation parameter is arbitrary. New TOP-1
objects must not be replaced by the obstructed concrete interpretation.

## Interface and current work

`Language r n F` decodes the full literal language test, with all five
constructors and leastness over all objects. `FullTable r n V F S`
decodes the full literal Tarski test, including its domain condition,
negation, implication, and the quantifier over every updated assignment.
The width `n` is an internal object throughout.

`languageOfRow` constructs the least language from a closed bound and
one explicit separation instance. `Language.induct` uses one separation
instance for the particular induction predicate. Assignment updates are
constructed from pairing and an explicit graph exchange instance.

The first batch is submitted for GitHub Actions; no compiled result is
claimed before its actual run succeeds. Local Lean compilation is not
used. The default audit, replay, comparator, and budget settings remain
the acceptance checks.

## Remaining construction

1. Derive constructor closure of the language bound from the new common
   rank interface and supply its actual separation instance.
2. Construct both full satisfaction sets from coherent partial tables,
   with every separation and set-existence input explicit.
3. Produce the internal PA witness formula and the first four component
   proofs in `L1.Top.TableProof`, for the exact same K, l, r, V, W, e.
4. Give TOP-3 the same language and tables. Its transported assignment
   must be chosen before the formula, for each internal width.

The package remains DOING. These intermediate lemmas do not complete
T13–T17, the H6 consumer, or the final equivalence.
