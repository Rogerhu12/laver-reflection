# I4 · Earlier proof lines

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

Import `LTF.I.References`. The names below are in `LTF.I.References`.
All theorems use the unchanged `B.prfAt`, with proof first and conclusion
second. The target files are `ReferenceContext` and `ReferenceAlternative`.
The last two slots bound by the instruction tests in `I.Cases` are the
conclusion and the tail.

* `genReferences` discharges the empty-context generalization sequent.
  `genPrior` uses the original `Lines.Reading.context`. The same variable
  and premise occur in the instruction and the tag-4 conclusion.
* `directMP` recovers both checked suffixes from the scan in every PA
  model. `scannedPA` and `scannedPrior` give the full two-suffix result
  for any tape with a raw scan, including overlapping certificates.
  The indices count from the tail. The first points to the tag-3
  implication and the second to its antecedent. `chainDrops` composes
  internal indices. The budget for the tail gives strict descent.
* `decomposedPA` is the unconditional empty-context MP alternative for
  **all** formats. It retains each checked conclusion of the active
  suffix, the exact two distances, actual suffixes of the original
  proof, strict inequalities and the same premise. A separately checked
  component is identified by its placement equation. In `mpSuffixPrior`
  the original prior reads all full checked suffixes, including the
  first input to the inner MP of a splice.

## When rechecking would be needed

Write `J(u,s,t) = u + s*t`, with s the binary place multiplier of u.
A fixed MP has implication tape t and antecedent tape u. Its immediate
tail is J(u,s,t), while the Horn premise for the antecedent checks u.
The splice first applies a fixed implication to a raw checked tape.
Its inner MP has no separately supplied certificate for the combined
tape. The outer antecedent again occurs with an older tape appended.

`sequent_iff_carry` proves that requiring `B.prfAt` on **both entire
suffixes** for every active MP is equivalent to the pair of empty-context
sequents `fixedCarry` and `mixedCarry` in `ReferenceBridge`. They require
rechecking exactly the extensions above and the inner MP. Both are open
as uniform PA deductions. `mpReferences` and `mpPrior` show their exact
consumers. `fixedCarry_eval` and `mixedCarry_eval` check the two formulas
on ordinary numbers. No countermodel or unprovability is claimed.

## Using the checked alternative

`certDrops` and `metaDrops` prove the actual offsets. `certSpan`,
`metaSpan` and `Segment.wire` show that removing appended rows keeps a
segment of this same tape. `segmentMP` uses the extra induction clause
only for these shorter segments. `segmentInduction` discharges that
clause and returns the original input of `Lines.conclude`.

`interpret` applies this route to the actual reading and local context.
Its five semantic inputs are explicit in `SemanticSteps`. The MP law
is applied twice for a splice. The generalization law uses the very
same quantified formula. These semantic inputs remain obligations of
the line interpretation. I4 supplies reference recovery alone.
