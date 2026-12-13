# G · Adjacent levels

The entry point is `LTF.G.Arena.fromRecords` in `RawSyntax.lean`.
`Arena.reflects` proves four raw transfer instances by relativization of
explicit formulas in eight slots. The remaining inputs are `Arena` and
availability of pure tests on each cut. `Arena.readOld` restricts a high
test to old inputs with its parameters unchanged.
`Arena.level` derives the required row and
bisimulation operations. No quotient closure assumption is needed.
`Arena` requires F's shift, cut laws and E/F's eligible record outputs with
their two read cases. `Arena.tests` derives all three names from readability of pure predicates.
`Arena.unit` and `Arena.slice` derive the inputs for `LTF.G.represent`.
It returns a raw label t, a proof of W, the exact raw row, the range in the
quotient, transitivity and the biconditional at every equivalent code.
`Adj.map_eq`, `Adj.change_reps` and `Adj.range_unique` handle change of
representatives and uniqueness. `Initial.good_iff`, `sim_up`, `sim_down`
derive both transfer laws from initiality and bounded cuts on old rows.
`RecordOps` needs an unfiltered lower segment and three cuts, with no
assumption on the existence of a set model.

For F's `Omega.Bottom.exactRow` use `Arena.bottomRow` with M the subtype
of members of omega, U the quotient and mem projected along Subtype.val.
`Bottom.inside` uses an induction instance for membership in omega.
`Bottom.zeroRow`, `successor` and `strictOrder` supply the row descriptions.
The joint test `Joint.lean.in` uses F at 4233532c8. It builds a G bottom
from F's order and induction operations and constructs F's `Omega.Bottom`.
It uses separate short tests for well-foundedness and containment.
Run `lake env lean --stdin < LTF/G/Joint.lean.in` after compiling F and G
in the same checkout. This optional test is outside the default build.
The model interface does not discharge F's arithmetic `Triple.Rules`.

Independent joint build and kernel replay passed for all 14 modules at
efb9067. The b6325cc snapshot built 17 of 20 modules. The high-level
subtype projection in Arena.initial has since been made explicit.
Later modules are awaiting verification.
Use `lake build`, `lake env lean LTF/G/Check.lean` and `lake env leanchecker --verbose LT LTF`.
Each module includes type or dependency queries.

- `TwoLevels.inclusion` and `subrow` use F's shift on auxiliary formulas, a fixed first cut and E's raw comprehension. `Raw.rows` specializes inclusion to finite row operations.
- `Rows.encode`, `Level.sim_iff`, `Level.extensional`, `foundation` and `separate` work with coded relations on raw labels. `Cuts` lists the four required comprehension instances. No external well-foundedness of the label relation is required.
- `Adj.boundary`, `descend`, `power`, `infinity` and `replacement` use the inclusion. `TV` is existential reflection for pure formulas. The upper parameter in `HighCut` must be available to raw comprehension.
- `Level.restriction` projects a bounded record. `Internal.transferSat` uses set-coded syntax, including formula trees in the fixed part. `Segment.identify` computes the height. `Numerals.Kit.realize` builds a finite graph. `instanceAtTop` is conditional on the final level for the specified index. No internal universal embedding axiom is used.
- `Derivation.schemaTransferPA` is a PA derivation template for descent. `Derivation.Lines.allLines` uses PA induction with explicit local sequents. Neither identifies concrete checking or satisfaction predicates.

Open work includes the auxiliary formula and quotient translations for the listed transfer and cut premises, the ambient `RankLaws` and `Internal.Coding` lemmas, the concrete syntax interpretation and the uniform arithmetic sequent proofs. No proof of the main equivalence is claimed.
