# B4 · Import from the independent checker

> Historical record from [the original development](../../../README.md). See the [current proof map](../../../../PROOF_MAP.md) for the completed results.

The proof candidate is [09597e9](https://github.com/Rogerhu12/laver-reflection/commit/09597e9cbcc72655c5ccef2b72907c4d455b4bea) on `integration/B4`, with upstream `936df827f0490d2cf418b4e236694b5ab66a7d8c`. The original `ltf/b4` ref still pointed to `5ef4d3f`. The earlier patch was restored in `fc325f9`.

## Entry points

* [Import.lean](../../../../../LTF/B/FromTape/Import.lean) exposes `LTF.B.FromTape.rawImport` on the original five-slot `LaverReflection.translate` and `LaverReflection.prfTE` builders. The assignment is `(q,u,d,a,b)`. The original proof code is `d`. The extended assignment `(v,e,q,u,d,a,b)` gives `(v,u,e,a,b)` under `I.Direct.newRow`, preserving the closed instance `u`.
* `Source.proof_iff` and `Translate.translate_iff` unpack the two checker premises. `appendTranslation` replays the input and appends the implication and modus ponens. The output retains rows for `q`, `q → v` and `v`. The ordinary translation alone does not implement the branch test. `ordinaryProof` handles unrecognized instances in PA with empty context.
* `hc (c : LTF.B.UpperInput) : LTF.I.Direct.Recode LTF.I.Direct.independent LTF.I.Direct.implementation` uses `B.generator_PA c` for recognized instances. [H5.lean](../../../../../LTF/B/FromTape/H5.lean) supplies this same `c` to `Remaining.c` and `hc c` to `Remaining.hc` through `Endpoint.FromL1.remaining`. The U1 variant is `fromUpper`. B3 supplies the reverse conversion separately.

## Open checks and standalone obligation

No remote Lean run, axiom output or kernel replay has been verified for this candidate. The source checks in [Import.lean](../../../../../LTF/B/FromTape/Import.lean), [Recognized.lean](../../../../../LTF/B/FromTape/Recognized.lean) and [H5.lean](../../../../../LTF/B/FromTape/H5.lean) still need the [Lean job for the proof commit](https://github.com/Rogerhu12/laver-reflection/commit/09597e9cbcc72655c5ccef2b72907c4d455b4bea/checks). All 136 Lean blob hashes match the submitted sources. The copied `LaverReflection` namespace agrees with the independent statement at this revision.

For a standalone forward conversion without the upper input, [Recognized.lean](../../../../../LTF/B/FromTape/Recognized.lean) gives the proposed equivalence `Period.recode_iff`. The precise open sequent is `Period.OnPeriod` in namespace `LTF.B.FromTape`, with `LTF.I.Direct` open.

```lean
Proof [] (.imp (I.Translation.recognized (.var 1))
  (.imp independent.translate (.imp independent.proof result)))
```

Here `result` is exactly `.ex (.ex (.and (implementation.translate.sub newRow) (implementation.proof.sub newRow)))`. On a recognized instance, `Period.packed_iff` requires an output of `I.Translation.special` and a checked proof of that output. The ordinary translation cannot be substituted for it. The current construction of this sequent requires the shared upper input.
