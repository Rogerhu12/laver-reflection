# G · The adjacent representative

`LTF.G.Arena.fromRecords` in [RawSyntax.lean](RawSyntax.lean) is the
model-level entry point for task G. Given an arena, slots for pure predicates
on each cut and a level index, it returns a raw label t and a proof of W(t).
Its raw members are exactly the old well-founded labels. In the upper
quotient it represents the transitive range of the old quotient. For every
u equivalent to t and every good v, [v] belongs to [u] iff v is equivalent
to the image of an old good label. The raw row itself need not be saturated.

## Inputs and deductions

- F supplies the cut and shift laws including transfer for auxiliary tests.
  The record interface in [Arena.lean](Arena.lean) needs eligible outputs,
  positive row interpretation and the in-range and outside read laws from E/F.
  The formula slots include truth and restriction to a raw row.
- `TwoLevels.inclusion`, `subrow`, `Arena.reflects` and `readOld` give
  inclusion transfer, subrows, the four fixed formulas and reuse of high
  parameters on old inputs. `Arena.level` constructs both row structures.
- `Initial.good_iff`, `sim_up` and `sim_down` derive transfer of W and coded
  bisimulation. `represent`, `Adj.map_eq`, `change_reps` and `range_unique`
  give the representative, invariance and uniqueness. No set model is assumed.
- [Check.lean](Check.lean) imports all G modules. `exactRange` checks the type
  used by `Adj.powerAbove`, `infinity` and `replacement`. For F's
  `Omega.Bottom.exactRow` use `Arena.bottomRow` with the natural-number
  subtype and the whole quotient as row codes.

## Verification

The joint build on Lean 4.34.1 recorded in docs/WORK_LEDGER.md at 54319ed
passed all 23 modules at 6d4c2dafd30e, joint import and axiom audit.
The only dependencies reported were propext, Classical.choice and Quot.sound.
The [branch build](https://github.com/Rogerhu12/laver-reflection/actions/runs/49090120103)
independently built all 23 G modules from scratch on Lean 4.34.1 at the
same revision. All 44 jobs passed. The runner saved a branch cache.
The type and dependency queries ran with the build. Warnings concern
deprecated simplification names, an unused argument and proposition-valued
definitions. The earlier 14-module version efb9067 passed kernel replay.
Full replay of this version and the optional F test are unconfirmed.

```sh
lake build
lake env lean LTF/G/Check.lean
lake env leanchecker --verbose LT LTF
lake env leanchecker --fresh LTF.G.Check
```

[Joint.lean.in](Joint.lean.in) targets F at 4233532c8. In a joint checkout
after building both packages, run `lake env lean --stdin < LTF/G/Joint.lean.in`.

## Open beyond this lemma

`instanceAtTop` uses the specified external index only. The ambient
`RankLaws`, `Internal.Coding`, final tower inputs and agreement with the
actual set formula need proofs. `Derivation.schemaTransferPA` and
`Derivation.Lines.allLines` are syntactic transformations. Concrete coded
satisfaction, uniform validation of all local sequents and F's matrix
sequent remain open. No main equivalence is claimed.
