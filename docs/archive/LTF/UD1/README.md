# UD1 · Coding the table in pure ZF

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

The base is `integration/U1` at `7bc3d0b16f01db23babab30b0497b2cf7e365f7b`.
[Assembly](../../../../LTF/UD1/Assembly.lean) builds `LTF.UD1.inputs : LTF.U1.Arithmetic.CodeInputs`.
[Audit](../../../../LTF/UD1/Audit.lean) checks D01–D15 separately and consumes the result at
`LTF.U1.upper`. Geometry and the orbit measurements are the only
arguments of `LTF.UD1.upper`. The geometric G23 issue is outside this package.

## Reading the derivations

* The index 0 denotes the unit. The positive left powers are read with
  predecessor offset 1. Coverage and the least return give totality and
  injectivity on the initial segment. The indexed LD square reuses the
  same four outputs across its five occurrences.
* The iteration predicate compares a history with every competing history
  defined through the current index. Agreement at an earlier index can
  therefore be applied to the very history used at the next step.
* At position `n`, let `Z = B^n` and `B = d+1`. The update is
  `c' = c + Z*x`. The new cell takes quotient zero and remainder `c`.
  For `i < n`, PowerFactor derives `Z*x = B^i*(B*t)` by induction
  with a varying multiplier. An old digit then retains its remainder and
  changes its quotient to `q+t`. The strict bound and the new quotient
  bound refer to that same updated code. The induction variable and the
  original exponent parameter are kept separate in PackingPrefix.
* Two successful readings of slot 2 at one address can have different
  quotient and remainder witnesses. The outer division by the common
  place value identifies the high parts. The inner division by the radix
  identifies the digits. The negative test uses this reverse implication
  before invoking the earliest positive hit in the row of the generator.
* Bound and value conversions are Hilbert trees. The final existential
  level and code use slots 1 and 2. Only the original U1 readout closes
  them and discharges the outer guard at slot 0.

## Subproblem budgets

The finer split below replaces the coarse estimates for the expanded
items in [U1](../../tasks/next/U1.md). Each source module is charged
once. The right column gives a source line budget and its resplit point.
Shared helpers are charged to their first listed use. The actual checks
and their axiom lists are emitted by the imported Lean modules.

| Item | Main result or consumer | Source modules | Budget / resplit |
| --- | --- | --- | ---: |
| D01 | `totality` | [LeftValues](../../../../LTF/UD1/LeftValues.lean), [Prefix](../../../../LTF/UD1/Prefix.lean), [Bounds](../../../../LTF/UD1/Bounds.lean), [Injective](../../../../LTF/UD1/Injective.lean), [Coverage](../../../../LTF/UD1/Coverage.lean), [Total](../../../../LTF/UD1/Total.lean) | 510 / 1020 |
| D02 | `increment` | [Increment](../../../../LTF/UD1/Increment.lean) | 200 / 400 |
| D03 | `distributivity totality` | [Index](../../../../LTF/UD1/Index.lean) | 260 / 520 |
| D04 | `noZero` | [FirstZero](../../../../LTF/UD1/FirstZero.lean) | 125 / 250 |
| D05a | `Iteration.seed` | [Seed](../../../../LTF/UD1/Seed.lean) | 160 / 320 |
| D05b | `Iteration.appendOne` | [IterPair](../../../../LTF/UD1/IterPair.lean), [IterExtension](../../../../LTF/UD1/IterExtension.lean) | 280 / 560 |
| D05c | `Iteration.continueRecord` | [IterFields](../../../../LTF/UD1/IterFields.lean), [IterProgress](../../../../LTF/UD1/IterProgress.lean) | 280 / 560 |
| D05d | `Iteration.normalizedLaw` | [IterRecursion](../../../../LTF/UD1/IterRecursion.lean), [IterInitial](../../../../LTF/UD1/IterInitial.lean), [IterSuccessor](../../../../LTF/UD1/IterSuccessor.lean) | 400 / 800 |
| D05e–07 | `addition, multiplication, exponentiation` | [IterLaws](../../../../LTF/UD1/IterLaws.lean) | 310 / 620 |
| D08a | `Scale.liftAdd, Scale.liftMul, Scale.liftPow` | [Scale](../../../../LTF/UD1/Scale.lean), [Inst](../../../../LTF/UD1/Inst.lean) | 315 / 630 |
| D08b | `IterScale.pow170` | [IterScale](../../../../LTF/UD1/IterScale.lean) | 620 / 1240 |
| D08c | `GraphStep.mulStep, Radix.powerStep` | [GraphStep](../../../../LTF/UD1/GraphStep.lean), [PowerStep](../../../../LTF/UD1/PowerStep.lean), [ZeroSteps](../../../../LTF/UD1/ZeroSteps.lean) | 230 / 460 |
| D08d | `AddAssoc.associate` | [AddOutput](../../../../LTF/UD1/AddOutput.lean), [AddAdvance](../../../../LTF/UD1/AddAdvance.lean), [AddPath](../../../../LTF/UD1/AddPath.lean), [AddAssoc](../../../../LTF/UD1/AddAssoc.lean) | 370 / 740 |
| D08e | `MulDistrib.expand` | [MulOutput](../../../../LTF/UD1/MulOutput.lean), [IterProduct](../../../../LTF/UD1/IterProduct.lean), [MulAdvance](../../../../LTF/UD1/MulAdvance.lean), [MulBridge](../../../../LTF/UD1/MulBridge.lean), [MulDistrib](../../../../LTF/UD1/MulDistrib.lean) | 410 / 820 |
| D08f | `MulAssoc.expand` | [MulPath](../../../../LTF/UD1/MulPath.lean), [MulAssoc](../../../../LTF/UD1/MulAssoc.lean) | 260 / 520 |
| D08g | `AddOrder.derive` | [AddOrder](../../../../LTF/UD1/AddOrder.lean), [AddRight](../../../../LTF/UD1/AddRight.lean), [AddMono](../../../../LTF/UD1/AddMono.lean) | 590 / 1180 |
| D08h | `MulOrder, MulCompare` | [MulOrder](../../../../LTF/UD1/MulOrder.lean), [MulCompare](../../../../LTF/UD1/MulCompare.lean) | 530 / 1060 |
| D08i | `MulGap.derive` | [AddGap](../../../../LTF/UD1/AddGap.lean), [AddBlocks](../../../../LTF/UD1/AddBlocks.lean), [MulGap](../../../../LTF/UD1/MulGap.lean) | 480 / 960 |
| D08j | `Address.bounded, Address.injective` | [Address](../../../../LTF/UD1/Address.lean), [AddressBound](../../../../LTF/UD1/AddressBound.lean) | 330 / 660 |
| D08k | `PackingPrefix.digits` | [PackingPrefix](../../../../LTF/UD1/PackingPrefix.lean), [StartCode](../../../../LTF/UD1/StartCode.lean), [Append](../../../../LTF/UD1/Append.lean) | 620 / 1240 |
| D08l | `Radix.write` | [RadixBound](../../../../LTF/UD1/RadixBound.lean), [RadixWrite](../../../../LTF/UD1/RadixWrite.lean) | 230 / 460 |
| D08m | `CellWrite.earlier, CellWrite.last` | [CellTerms](../../../../LTF/UD1/CellTerms.lean), [CellWrite](../../../../LTF/UD1/CellWrite.lean), [LastCell](../../../../LTF/UD1/LastCell.lean) | 530 / 1060 |
| D08n | `PowerFactor.derive` | [PowerProduct](../../../../LTF/UD1/PowerProduct.lean), [PowerFactor](../../../../LTF/UD1/PowerFactor.lean) | 240 / 480 |
| D08o | `Quotient.finish` | [Quotient](../../../../LTF/UD1/Quotient.lean), [QuotientBound](../../../../LTF/UD1/QuotientBound.lean), [QuotientEq](../../../../LTF/UD1/QuotientEq.lean), [MulLower](../../../../LTF/UD1/MulLower.lean), [MulPositive](../../../../LTF/UD1/MulPositive.lean), [PowPositive](../../../../LTF/UD1/PowPositive.lean) | 800 / 1600 |
| D08p | `Earlier.derive` | [Earlier](../../../../LTF/UD1/Earlier.lean), [Relabel](../../../../LTF/UD1/Relabel.lean), [CellRead](../../../../LTF/UD1/CellRead.lean), [EdgeRead](../../../../LTF/UD1/EdgeRead.lean) | 530 / 1060 |
| D08q | `Growth.growth, digits` | [Growth](../../../../LTF/UD1/Growth.lean), [PickDigit](../../../../LTF/UD1/PickDigit.lean), [Pack](../../../../LTF/UD1/Pack.lean) | 310 / 620 |
| D09a | `Digits.backward, Comparison.uniqueDigit` | [Digits](../../../../LTF/UD1/Digits.lean), [Comparison](../../../../LTF/UD1/Comparison.lean) | 520 / 1040 |
| D09b | `BlockUnique.derive` | [Order](../../../../LTF/UD1/Order.lean), [BlockBound](../../../../LTF/UD1/BlockBound.lean), [BlockOrder](../../../../LTF/UD1/BlockOrder.lean), [BlockView](../../../../LTF/UD1/BlockView.lean), [BlockUnique](../../../../LTF/UD1/BlockUnique.lean) | 500 / 1000 |
| D09c | `Nested.derive` | [Nested](../../../../LTF/UD1/Nested.lean), [ReadNested](../../../../LTF/UD1/ReadNested.lean) | 180 / 360 |
| D09d | `GraphLink.readNode` | [GraphNat](../../../../LTF/UD1/GraphNat.lean), [GraphForm](../../../../LTF/UD1/GraphForm.lean), [GraphMove](../../../../LTF/UD1/GraphMove.lean), [GraphLink](../../../../LTF/UD1/GraphLink.lean) | 430 / 860 |
| D09e | `LinkUnique and edge transport` | [LinkUnique](../../../../LTF/UD1/LinkUnique.lean), [Edge](../../../../LTF/UD1/Edge.lean), [EdgeShift](../../../../LTF/UD1/EdgeShift.lean) | 360 / 720 |
| D09f | `CellShape.derive` | [CellNodes](../../../../LTF/UD1/CellNodes.lean), [CellShape](../../../../LTF/UD1/CellShape.lean), [CellFrame](../../../../LTF/UD1/CellFrame.lean) | 370 / 740 |
| D09g | `CellTwin.uniqueDigit` | [CellMatch](../../../../LTF/UD1/CellMatch.lean), [CellSplit](../../../../LTF/UD1/CellSplit.lean), [CellTwin](../../../../LTF/UD1/CellTwin.lean) | 570 / 1140 |
| D09h | `ReadDigit.uniqueDigit` | [CellBlock](../../../../LTF/UD1/CellBlock.lean), [ReadDigit](../../../../LTF/UD1/ReadDigit.lean) | 300 / 600 |
| D10a | `AddOne.comparison` | [AddOne](../../../../LTF/UD1/AddOne.lean) | 160 / 320 |
| D10b | `Small.smallCode` | [SmallTerms](../../../../LTF/UD1/SmallTerms.lean), [CodeSize](../../../../LTF/UD1/CodeSize.lean), [SmallCode](../../../../LTF/UD1/SmallCode.lean) | 210 / 420 |
| D11a | `Canonical.convert` | [Canonical](../../../../LTF/UD1/Canonical.lean) | 200 / 400 |
| D11b | `View.applyCell` | [Views](../../../../LTF/UD1/Views.lean), [CellView](../../../../LTF/UD1/CellView.lean) | 180 / 360 |
| D11c | `View.readBound, View.showBound` | [Value](../../../../LTF/UD1/Value.lean), [BoundView](../../../../LTF/UD1/BoundView.lean) | 230 / 460 |
| D11d | `cells` | [Cells](../../../../LTF/UD1/Cells.lean) | 60 / 120 |
| D12 | `StepValue.generator` | [StepValue](../../../../LTF/UD1/StepValue.lean), [StepCell](../../../../LTF/UD1/StepCell.lean), [Generator](../../../../LTF/UD1/Generator.lean) | 180 / 360 |
| D13 | `Square.distrib` | [Forward](../../../../LTF/UD1/Forward.lean), [Distribute](../../../../LTF/UD1/Distribute.lean) | 330 / 660 |
| D14a | `GuardBounds.size` | [GuardBounds](../../../../LTF/UD1/GuardBounds.lean) | 120 / 240 |
| D14b | `Powers.comparePowers` | [Two](../../../../LTF/UD1/Two.lean), [PowerUnique](../../../../LTF/UD1/PowerUnique.lean) | 170 / 340 |
| D14c | `Powers.large` | [Large](../../../../LTF/UD1/Large.lean), [CompareSize](../../../../LTF/UD1/CompareSize.lean) | 150 / 300 |
| D15 | `Exclusion.noEarly` | [Reverse](../../../../LTF/UD1/Reverse.lean), [ReverseView](../../../../LTF/UD1/ReverseView.lean), [NoEarly](../../../../LTF/UD1/NoEarly.lean) | 240 / 480 |
| U1 | `inputs, upper` | [Assembly](../../../../LTF/UD1/Assembly.lean), [Audit](../../../../LTF/UD1/Audit.lean) | 120 / 240 |
