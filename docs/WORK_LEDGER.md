# Work ledger

## Scope

The only target is the PA equivalence for the pure rank-embedding scheme.
Choice, Wholeness, forcing, other large-cardinal comparisons and growth
bounds are outside this project. Counts below cover a specified set of
files. They do not measure the fraction of the mathematical proof.

## Joint build on 2026-12-13

The proof tree at `ad499e9` passed `lake build` and `lake env lean Audit.lean`
on Lean 4.34.1. A second build reused the outputs. **351 / 351 modules**
compiled, including the 18 shared modules and the six adapters. The audit
visited 16,485 safe declarations. The reported axioms were `propext`,
`Classical.choice` and `Quot.sound`. A previous negative test rejected
an injected axiom.

| Package | Revision | Modules built / present | Source lines | Unbuilt modules |
| --- | --- | ---: | ---: | --- |
| [A](../tasks/A.md) | [`159a83075d9b`](https://github.com/Rogerhu12/laver-reflection/tree/159a83075d9b59ee5cc0df84d9cb73956487d15f/LTF/A) | 66 / 66 | 8,612 | None |
| [B](../tasks/B.md) | [`ba696f7a9553`](https://github.com/Rogerhu12/laver-reflection/tree/ba696f7a9553909d5739a23e9eb47b0110d0d9df/LTF/B) | 62 / 62 | 8,915 | None |
| [C](../tasks/C.md) | [`cc957394115a`](https://github.com/Rogerhu12/laver-reflection/tree/cc957394115ab04ed66892a3a1a3e8d1a865f58a/LTF/C) | 57 / 57 | 8,293 | None |
| [D](../tasks/D.md) | [`8fc859b0c74f`](https://github.com/Rogerhu12/laver-reflection/tree/8fc859b0c74fb0658b5ea66b052a6a46ca14ef22/LTF/D) | 28 / 28 | 3,027 | None |
| [E](../tasks/E.md) | [`213ba2db3e30`](https://github.com/Rogerhu12/laver-reflection/tree/213ba2db3e30aabcd34047023319ef3228f5ae39/LTF/E) | 38 / 38 | 5,995 | None |
| [F](../tasks/F.md) | [`59b084660188`](https://github.com/Rogerhu12/laver-reflection/tree/59b084660188c40a42e739bf1d6f3ccb58b47d93/LTF/F) | 27 / 27 | 3,523 | None |
| [G](../tasks/G.md) | [`177dfd64200a`](https://github.com/Rogerhu12/laver-reflection/tree/177dfd64200a1ef087f94ca8d377f0b360368081/LTF/G) | 23 / 23 | 2,646 | None |
| [I](../tasks/I.md) | [`8899ad1b6acf`](https://github.com/Rogerhu12/laver-reflection/tree/8899ad1b6acf69d54b33d54822cf7c2ca99f4693/LTF/I) | 26 / 26 | 2,719 | None |
| Total | | **327 / 327** | **43,730** | 0 |

The counts cover the package Lean files only. The six adapters under
[`LTF/Integration`](../LTF/Integration) add 2,439 lines. They use the
public test fragments at these revisions, with the exception of
[`Readback`](../LTF/Integration/Readback.lean), which uses the verified
[earlier F adapter](https://github.com/Rogerhu12/laver-reflection/blob/3501b1335dc94bf39bf8cd2cf043aab2e048fae3/LTF/F/Joint.lean.in).
The later optional F template at `59b0846` left an unsolved definability
goal in `collectAt`, line 558. Its new `Decode.finish` is excluded. The 27
compiled files in that row do not depend on it.

Kernel replay passed for the [previous joint build](https://github.com/Rogerhu12/laver-reflection/tree/1629e360610de4c22055edf120943a7df1e884dd)
in separate checks of the 313 package files with the shared library and
the five adapters. The new build has its own replay check.

## Open mathematical units

* **Reflection implies LT.** [A](../LTF/A/TruthEquation.lean) gives the
  closed truth equation. [B](../LTF/Integration/Generate.lean) gives the
  generation proof from `UpperInput`, a specific pure ZF proof tape. No
  closed inhabitant is known in this tree. [C](../LTF/Integration/FixedTape.lean)
  provides `Direct.withTail` from two checked sequents, `segmentInput` and
  `readout`. They still require geometric and arithmetic deductions.
* **LT implies reflection.** [D](../LTF/D/Emit.lean) needs PA to derive
  `dataSentence` at arbitrary internal lengths. [F](../LTF/Integration/Readback.lean)
  needs concrete choices for the item and test formulas, together with
  extension, histories, eligibility, root and step proofs for those choices.
  The separate [expanded assembly](../LTF/I/Integration.lean) specifies
  the head classification, interpretation of logical and ZF rows, record
  qualification, descent for the active numeral, inference rules and
  readback. [E](../LTF/I/Record.lean) and [G](../LTF/I/Adjacent.lean)
  require actual arithmetic predicates and proofs in the same trial.
* **Agreement with the statement.** [I](../LTF/I/Translate.lean) still
  needs full correctness of the ordinary translation. The first-return
  LT formulas agree by reduction. The independent reflection sentence
  and the implementation use different encodings. [`Direct.target_iff`](../LTF/Integration/Compare.lean)
  requires formation, substitution, proof recoding and truth comparison
  in each direction. All eight inputs remain open at this revision.

The [follow-up statements](../tasks/README.md#follow-up-statements) assign
the next checkable units. They form part of one proof of the same target.

## Independent statement and build checks

The [isolated statement](../src/Challenge/LaverReflectionChallenge.lean)
has 612 lines and imports only Init. Its single open theorem is excluded
from all proof-library counts. The [sandboxed comparison test](https://github.com/Rogerhu12/laver-reflection/actions/runs/49092723127)
rejected a weakened implication and a change to the definition of RFN.
It accepted a matching control on a weaker test target. The original
theorem has no submitted solution.

The [first main run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49088629309)
failed because Git omitted an empty package directory and still saved
the completed modules. The [second main run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49091329143)
restored 119 files from that exact cache and built only the LTF root.
Its audit and replay cover the 18 shared modules at `54319ed`.
The [joint Linux run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49094877718)
tests the earlier 336-module revision `1629e36`.
