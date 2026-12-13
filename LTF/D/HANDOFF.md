# D2 · Internal actions, edges and iteration

Baseline 5ef4d3f passed integration. New declarations are pending
Lean verification. Check with `lake build LTF.D.Check` and
`lake env lean LTF/D/Check.lean`, including the axiom reports.

* `Step.leastPeriodProof` and `Step.compositionProof` treat active
  rows and composition in PA.
* `Exact.actSpec`, `actionStrict` and `realizedBelow` track the
  domain of the unsaturated partial action.
* `Exact.mapProof`, `transProof`, `imageProof` and `powerProof`
  target closed PA implications from LT. The auxiliary levels
  come from `Exact.levelsProof`. The column uses the full radix
  s. The power construction quantifies the exponent inside PA.
  `Exact.poweredBaseProof` keeps the actual orbit, final gap and
  the internally quantified powers of row one in the same table.

The external ladder is separate. Remaining work includes the
initial jump, the synchronized chain and its encoding into
`Coordinates.blocks`. The target `PA Supply.dataSentence` via
`Coordinates.blockData` is open.
