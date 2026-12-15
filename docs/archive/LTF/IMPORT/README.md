# Import independent certificates

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

This package reuses the proof-certificate construction from
`LTF/B/FromTape/` and checks its application to the current lower consumer.
The source candidate was B4 commit
`ec5cb8de778af2acf7f5e01bf19f4af9866bc169`; its 136 Lean modules are
preserved here with the repairs required by remote CI.

## Exact predicates

The input predicates are the original five-slot builders
`LaverReflection.translate` and `LaverReflection.prfTE`.
The incoming tuple is `(q,u,d,a,b)`. The new existential witnesses are
`e,v`; the output tuple retains the same closed arithmetic instance
`u`, and the source proof number remains `d`.

`B.FromTape.rawImport` constructs an ordinary implementation translation
and a checked proof of its result. It replays the original certificate,
appends the translation implication and its modus ponens conclusion,
and retains all three conclusions in the resulting tape. Its induction
ranges over internal codes and internal tape lengths in arbitrary PA
models.

## Branch selection and consumer

`ordinaryProof` treats inputs outside the recognized period branch.
For a recognized input, the required implementation output satisfies
`I.Translation.special`. The exact remaining branch is identified by
`B.FromTape.Period.recode_iff`; an ordinary output cannot substitute
for the special output.

`recodeWithInput` uses the shared `B.UpperInput` to supply this fixed
branch. `lowerWithInput` applies the resulting conversion directly to
`A.Period.lower`. The closed declarations in `Closed.lean` use `TRACE.input`, the same
checked input consumed by PERIOD. `recode` and `reflectionImp` have no
remaining arguments. `lower` only takes the implementation lower
implication; it takes no tape, recoder or fixed-period premise.

The package audit checks the original builders, ordinary branch, recoder
and independent lower implication. Acceptance requires a closed recoder
and a successful CI build with a joint import, type checks and an axiom audit.
The live queue records the accepted commit and run.

## Structural alignment

The `WitnessNormal*Index` modules read the original builders into small
`Formula` constructors and compose index equalities at each binder.
The seven alignment statements, `omegaSame`, `lowSame`, `highSame`,
`domainSame`, `targetSame`, `chainSame` and `elementSame`, retain their
exact types, as does the `dataSame` assembly. Their finite name bounds
and index correspondences are discharged before constructing the
original embedding tape. The proof conversion retains the original
`u` and `d` and its induction over internal codes and tape lengths in
arbitrary PA models.

The constructor comparisons have compiled in the remote integration
build. The build, joint import, type checks and axiom audit must all
pass at the same revision.

## Repaired intermediate identity

The original `Iterate.addShape` asserted literal equality between
`addSteps` and `steps addition`. Their first query uses temporary binding
names `11,12,13,14` and `12,13,14,15`, respectively. The formulas are
alpha-equivalent but are different syntax. The regression
`Iterate.addSteps_ne_steps` records that distinction.

The repaired `addShape` is an actual Hilbert tree from
`steps addition` to the original `addSteps`, constructed by
`Alpha.sound`. `convertAdd` consumes that tree by modus ponens; its
conclusion, `stepTape` and `stepCheck` keep the original target.
The two later first-query consumers now use their actual binding names
or the checked `Index.sound` conversion. The syntax regression is
separate from this internal derivation.
