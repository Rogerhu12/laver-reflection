# RULES handoff — C2-374e

## Exact goal

Owner: C2-374e, proof branch `integration/C2`. Queue claim:
`5b24351307621bb34ccf2f794ca014fc3ba4c806`.

Accepted SUPPLY base: `c28bca64892ab7a1ceb7cb9462b22888b868ab88`,
normally merged at `42ebbb09db1495172dc36474ab3d073c0b2b040a`.
RULES additions are confined to this group's `LTF/RULES/`.

The remaining targets are exactly:
```lean
LTF.H6.Pieces.Origin (LTF.H6.Pieces.Logic.tag 3)
LTF.H6.Pieces.Origin (LTF.H6.Pieces.Logic.tag 4)
LTF.H6.Pieces.Origin (LTF.H6.Pieces.Logic.tag 6)
```

They feed `Pieces.Logic.line` and the first three arguments of
`LTF.SUPPLY.Output.implementationLower`. All three remain open.
No H6 reading, checker, target, workflow or consumer has been changed.

## Compiled obstruction

At `28529ea1f926730d50b62f6662b40de2433fc2a1),
[run 49226282136, job 151439356317](https://github.com/Rogerhu12/laver-reflection/actions/runs/49226282136/job/151439356317)
compiled the following under default settings:

- `InstFailure.checkedFailure`: an actual self-instantiation row whose
  conclusion is not globally `H6.Pieces.Good`.
- `Dist.checkedFailure`: an actual fresh distribution instance.
- `SubstFailure.checkedFailure`: an actual safe replacement instance,
  retaining the original equality antecedent.
- `InstNorm.notSignedPA`: assignment normalization alone leaves the
  self-instantiation obstruction.
- `BoundedInst.fails`: any fixed standard number of cap iterations has
  a corresponding longer denial-chain obstruction.
- `DistCompletion.conflict` and `noLogicalCompletion`: an original
  challenge-zero mask forces a genuine fresh distribution axiom false.
  Adding that axiom to every old completion can make the class empty.

Ground examples retain original `B.Fm`, `B.check` and `B.prfAt`,
not a weakened catalogue condition. Arithmetic proofs quantify over
arbitrary PA models. Printed axiom sets contain only `propext`,
`Classical.choice` and `Quot.sound`.

**This does not refute the Origin sequents.** Origin includes the actual
trial, valuation, accepted tape and earlier-segment context. A global
Good counterexample does not construct a model of that context.

## Compiled repair steps

The same run compiled:

- `DistConstraints.criterion`: eventual nonempty completion for each
  sufficiently challenged old mask is equivalent to absence of persistent
  falsity, for arbitrary internal constraint, query and assignment.
- `DistConstraints.preserve`: source challenge amplification preserves
  arbitrary old positive information with an actual constraint-satisfying
  completion.
- `SelfSaturation.saturate`, `allSelf`, `positive`: all unchanged
  updates share a least spelling. One copy closes positive universal
  marks; one compatible table then satisfies every self-instantiation
  below an arbitrary internal cut, retaining original forcing.
- `DistRecovery.jointLater`, `jointPreserve`: one completion for the
  distribution obstruction family below any internal prefix, including
  nonstandard binder indices. This is a family-specific result.
- `RawRec`, `RawRun`, `RawAccess`, `RawFold`, `RawFoldGraph`,
  `RawTree`, `RawWF`: PA induction relates actual raw program
  execution to internal graph certificates. `RawTree.wfCases` retains
  original WF predicates for children, without externalizing syntax.

`DistFinite` handles an external standard `B.Fm` constraint, with
internal query and assignment unrestricted. It is not a solution for
nonstandard raw instances. Its first run failed on reserved binder
`matches`; this revision renames it `matching`.

## Next proof work

1. Invert actual free, safe and substitution programs and relate them
   to the internal formation graph.
2. Prove cross-sign agreement under fresh updates and safe substitutions.
   Do not assume different normalized codes are equal.
3. Prove joint logical completion and extension preserving a given old
   table. Nonfalsity of individual constraints alone is insufficient.
4. Return to exact Origin or repair shared reading and all its consumers
   while preserving the independent target. New truth is not old Good.

This revision adds `SelfExtension` (extension retaining old bits and
all self constraints), `RawValues`, `RawSubst`, `RawSafe`.
Remote verification of these additions is pending.

## Acceptance

The cited run compiled all new modules except DistFinite's reserved-name
error. It did not reach successful full audit or kernel replay.
The independent comparator remains open.

Original C2 is independently accepted:
`374ea859ab22f9fb210badd1228f045871ad4e1b`,
[run 49206198125 attempt 2](https://github.com/Rogerhu12/laver-reflection/actions/runs/49206198125/attempts/2).
Its closed geometry, pure ZF segment, upper input and PA consumer are
recorded in `LTF/C/C2.md`. RULES does not reopen that result.
