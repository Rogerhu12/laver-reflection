# E · Two-input records

These are finite-table and model theorems in Lean 4.34.1. They supply no PA
derivation. All public names below are in `LTF.E`.

## Finite statements

* `Test.wide`, `Test.edge`, `command_test`, `instance_clash`, `compress` and
  `abstraction` use the column witnesses. Abstraction costs one extra edge.
  The fresh tuple is selected after the action.
* `Binary.member` is the domain test and an existential `Read` along an
  actual chain. `Full` checks the two stored bits and a cell witness.
  `read_move`, `read_back`, `read_mono`, `Window.fromRead` and
  `Window.fromRefusal` supply transport and both bridge inferences.
* `History.qualification` chooses one record before all k, x, y. At k,
  a reading excludes the opposite formula sign at k+1 on the old
  parameters, P x and extended y. The inputs must be valid and fully
  eligible. The formula data include a sign evaluation tree, monotonicity,
  cell projection and slot order. No totality of finite signs is used.
  For depth n let g = 2(4·2^n − 3) + 6. Qualification starts at 17g+26.
  Queries require k+17g+22 ≤ len. `fixed_record` supplies a biconditional
  on extended inputs when the body is decided and the gate holds.
* `restrictionGraph` specializes to equality of visible keys. It needs
  preservation and reflection of key equality under simultaneous action,
  constancy on comparable labels and a `Domain` witness.
  `trialGraph` proves the cell instance from `Sync`, H ≥ 6, len ≥ 323 and
  one valid initial d. The first three edges supply the larger cell c.
  For 165 ≤ k and k+158 ≤ len and both inputs valid at k,
  membership at k+147 is equivalent to x ≤ d, y < c and y = P x.
  `trialRestriction` also gives existence and uniqueness at the input time.

## Downstream

`Transfer.graphOfTrials` and `Transfer.outputs` use selected histories,
common finite realizations and separate interpretations of read and body
tags. `Transfer.Presentation.history` depends only on the trial. A location
supplies the index bounds and eligible assignments. `Presentation.decode`
derives the observation from the synchronized chain.

The joint test `Consumers.lean.test` targets D a863cb3, F 24bdb5c and
G 6d4c2da. Its imports live on the other branches. With those modules built
in a joint checkout, run `lake env lean --stdin < LTF/E/Consumers.lean.test`.
`trialPair` checks the actual D pair and zero admission.
`FGConsumer.Names.arena` supplies G's output fields.
`FGConsumer.Names.fixedRaw` proves the bounded iff from raw rows and the
selected equality history. The equality test separates inputs by a
singleton row, using the zero label as an explicit parameter.
`FGConsumer.Names.graphInLevel` uses F's schedule and G's level to pass the
common relation to the quotient. It checks the equality, pair scan,
well-foundedness and bisimulation formulas in F's syntax.

Open inputs include a uniform enumeration of the label slots and formula
codes, F's actual history requests and presentation of the tags in each
trial, the cut bounds, and G's level structure. The finite and diagram
statements here do not construct the whole schedule or a PA proof.

## Checks

The source tree through `0f52268` passed a clean `lake build` (59 jobs),
`lake env lean LTF/E/Check.lean`, `lake env lean Audit.lean`, joint
import and `lake env leanchecker --verbose LT LTF` (56 modules including
all 38 in E). The additional test at `e258605` passed Lean via standard
input with the three revisions above. The inspected dependencies are
subsets of `propext`, `Classical.choice` and `Quot.sound`.
Fresh kernel replay passed for the repository root `LTF` and for the
joint test compiled as `Consumers.olean` with the same source. The latter
imports the trial, the E reader and qualification proofs, the F schedule
and the G graph and arena modules.
