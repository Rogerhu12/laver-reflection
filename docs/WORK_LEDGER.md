# Work ledger

## Scope

The only target is the PA equivalence for the pure rank-embedding scheme.
Choice, Wholeness, forcing, other large-cardinal comparisons and growth
bounds are outside this project. Counts below cover a specified set of
files. They do not measure the fraction of the mathematical proof.

## Local integration on 2026-12-13

These package snapshots were checked together over `817842b` with Lean
4.34.1. Each link points to the actual source directory at the tested
revision. Subsequent commits require their own checks.

| Package | Revision | Modules built / present | Source lines | Unbuilt modules |
| --- | --- | ---: | ---: | --- |
| [A](../tasks/A.md) | [`088f0ac927da`](https://github.com/Rogerhu12/laver-reflection/tree/088f0ac927da5ae3a3c3ecd4427a4b2b9599898d/LTF/A) | 45 / 45 | 6,852 | None |
| [B](../tasks/B.md) | [`cdeec0c55389`](https://github.com/Rogerhu12/laver-reflection/tree/cdeec0c5538961ed126edeab5441e6b2e36cea0c/LTF/B) | 54 / 54 | 7,905 | None |
| [C](../tasks/C.md) | [`a845d21e715b`](https://github.com/Rogerhu12/laver-reflection/tree/a845d21e715ba861ba376d8e57cf19a5e871961b/LTF/C) | 38 / 38 | 5,737 | None |
| [D](../tasks/D.md) | [`a863cb39234f`](https://github.com/Rogerhu12/laver-reflection/tree/a863cb39234fa3445355da68d3e3fc773095a91e/LTF/D) | 19 / 19 | 2,197 | None |
| [E](../tasks/E.md) | [`7ab8d0e6732c`](https://github.com/Rogerhu12/laver-reflection/tree/7ab8d0e6732cb9ac188f9056e77759a575e70454/LTF/E) | 33 / 33 | 5,360 | None |
| [F](../tasks/F.md) | [`24bdb5c368b6`](https://github.com/Rogerhu12/laver-reflection/tree/24bdb5c368b637c70c776141636ebbf0139fa455/LTF/F) | 15 / 15 | 2,214 | None |
| [G](../tasks/G.md) | [`6d4c2dafd30e`](https://github.com/Rogerhu12/laver-reflection/tree/6d4c2dafd30e2de2ea6598deabf0f082306f0398/LTF/G) | 23 / 23 | 2,646 | None |
| [I](../tasks/I.md) | [`753541399183`](https://github.com/Rogerhu12/laver-reflection/tree/7535413991839a7c29983c328e93c65a7f957027/LTF/I) | 6 / 6 | 875 | None |
| Total | | **233 / 233** | **33,786** | 0 |

The joint import and the axiom audit passed. Including the 18 shared
modules, the audit checked 13,009 safe declarations in 251 modules.
The only reported axioms were `propext`, `Classical.choice` and
`Quot.sound`. A separate negative test rejected an injected axiom.
The earlier 137-module snapshot through G at `efb9067` passed kernel
replay. The row counts above exclude the separate statement, handoffs
and the cross-package test template.

[H at 73c6c48](https://github.com/Rogerhu12/laver-reflection/tree/73c6c4875bb8369c0c2b18e4beabeacb032fb6e0/src/Challenge)
elaborated separately as a 612-line module importing only Init. The
placeholder is the isolated challenge theorem. No solution has passed
comparison. This file is outside the proof library.

## Mathematical review

* A needs the uniform truth equation in PA, including two witness
  fields and evaluation of the fixed bounded matrix.
* B needs a uniform verification derivation for the actual scanner.
  C must provide a fixed proof tape accepted by the pure ZF checker.
  An external well-founded universe does not supply that tape.
* D must derive the coordinates of a trial admitting zero at arbitrary
  positive length in PA. E, F and G must establish the record, adjacent
  level and single-trial readback rules for all internal inputs.
* I needs an assembly against the actual checker and translation.
  Review its hypotheses, the translation of all well-formed blocks
  and agreement with H separately. Conditional assembly leaves the
  equivalence open.

## Build feedback

The [first main run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49088629309)
built the LT files and failed when Lake looked for an empty LTF directory
absent from Git. The failed run saved a branch cache. A fresh export of the
corrected index passed the build and audit locally. A second local build
recompiled zero modules. A remote cache hit needs independent confirmation
in the runner log.
