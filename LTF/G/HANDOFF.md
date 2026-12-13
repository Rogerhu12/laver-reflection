# G · Adjacent levels

Work in progress in `LTF.G`. These sources are awaiting compiler and kernel checks.
Use a clean `lake build`, then `lake env leanchecker --verbose LT LTF`.
Each module includes type or dependency queries.

- `TwoLevels.inclusion` and `subrow` use F's shift on auxiliary formulas, a fixed first cut and E's raw comprehension. `Raw.rows` specializes inclusion to finite row operations.
- `Rows.encode`, `Level.sim_iff`, `Level.extensional`, `foundation` and `separate` work with coded relations on raw labels. `Cuts` lists the four required comprehension instances. No external well-foundedness of the label relation is required.
- `Adj.boundary`, `descend`, `power`, `infinity` and `replacement` use the inclusion. `TV` is existential reflection for pure formulas. The upper parameter in `HighCut` must be available to raw comprehension.
- `Level.restriction` projects a bounded record. `Internal.transferSat` uses set-coded syntax, including formula trees in the fixed part. `Segment.identify` computes the height. `Numerals.Kit.realize` builds a finite graph. `instanceAtTop` is conditional on the final level for the specified index. No internal universal embedding axiom is used.
- `Derivation.schemaTransferPA` is a PA derivation template for descent. `Derivation.Lines.allLines` uses PA induction with explicit local sequents. Neither identifies concrete checking or satisfaction predicates.

Open work includes the auxiliary formula and quotient translations for the listed transfer and cut premises, the ambient `RankLaws` and `Internal.Coding` lemmas, the concrete syntax interpretation and the uniform arithmetic sequent proofs. No proof of the main equivalence is claimed.
