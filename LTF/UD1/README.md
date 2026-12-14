# UD1 · Coding the table in pure ZF

The base is `integration/U1` at `7bc3d0b16f01db23babab30b0497b2cf7e365f7b`.
[Assembly](Assembly.lean) builds `LTF.UD1.inputs : LTF.U1.Arithmetic.CodeInputs`.
[Audit](Audit.lean) checks D01–D15 separately and consumes the result at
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
| D01 | `totality` | [LeftValues](LeftValues.lean), [Prefix](Prefix.lean), [Bounds](Bounds.lean), [Injective](Injective.lean), [Coverage](Coverage.lean), [Total](Total.lean) | 510 / 1020 |
| D02 | `increment` | [Increment](Increment.lean) | 200 / 400 |
| D03 | `distributivity totality` | [Index](Index.lean) | 260 / 520 |
| D04 | `noZero` | [FirstZero](FirstZero.lean) | 125 / 250 |
| D05a | `Iteration.seed` | [Seed](Seed.lean) | 160 / 320 |
| D05b | `Iteration.appendOne` | [IterPair](IterPair.lean), [IterExtension](IterExtension.lean) | 280 / 560 |
| D05c | `Iteration.continueRecord` | [IterFields](IterFields.lean), [IterProgress](IterProgress.lean) | 280 / 560 |
| D05d | `Iteration.normalizedLaw` | [IterRecursion](IterRecursion.lean), [IterInitial](IterInitial.lean), [IterSuccessor](IterSuccessor.lean) | 400 / 800 |
| D05e–07 | `addition, multiplication, exponentiation` | [IterLaws](IterLaws.lean) | 310 / 620 |
| D08a | `Scale.liftAdd, Scale.liftMul, Scale.liftPow` | [Scale](Scale.lean), [Inst](Inst.lean) | 315 / 630 |
| D08b | `IterScale.pow170` | [IterScale](IterScale.lean) | 620 / 1240 |
| D08c | `GraphStep.mulStep, Radix.powerStep` | [GraphStep](GraphStep.lean), [PowerStep](PowerStep.lean), [ZeroSteps](ZeroSteps.lean) | 230 / 460 |
| D08d | `AddAssoc.associate` | [AddOutput](AddOutput.lean), [AddAdvance](AddAdvance.lean), [AddPath](AddPath.lean), [AddAssoc](AddAssoc.lean) | 370 / 740 |
| D08e | `MulDistrib.expand` | [MulOutput](MulOutput.lean), [IterProduct](IterProduct.lean), [MulAdvance](MulAdvance.lean), [MulBridge](MulBridge.lean), [MulDistrib](MulDistrib.lean) | 410 / 820 |
| D08f | `MulAssoc.expand` | [MulPath](MulPath.lean), [MulAssoc](MulAssoc.lean) | 260 / 520 |
| D08g | `AddOrder.derive` | [AddOrder](AddOrder.lean), [AddRight](AddRight.lean), [AddMono](AddMono.lean) | 590 / 1180 |
| D08h | `MulOrder, MulCompare` | [MulOrder](MulOrder.lean), [MulCompare](MulCompare.lean) | 530 / 1060 |
| D08i | `MulGap.derive` | [AddGap](AddGap.lean), [AddBlocks](AddBlocks.lean), [MulGap](MulGap.lean) | 480 / 960 |
| D08j | `Address.bounded, Address.injective` | [Address](Address.lean), [AddressBound](AddressBound.lean) | 330 / 660 |
| D08k | `PackingPrefix.digits` | [PackingPrefix](PackingPrefix.lean), [StartCode](StartCode.lean), [Append](Append.lean) | 620 / 1240 |
| D08l | `Radix.write` | [RadixBound](RadixBound.lean), [RadixWrite](RadixWrite.lean) | 230 / 460 |
| D08m | `CellWrite.earlier, CellWrite.last` | [CellTerms](CellTerms.lean), [CellWrite](CellWrite.lean), [LastCell](LastCell.lean) | 530 / 1060 |
| D08n | `PowerFactor.derive` | [PowerProduct](PowerProduct.lean), [PowerFactor](PowerFactor.lean) | 240 / 480 |
| D08o | `Quotient.finish` | [Quotient](Quotient.lean), [QuotientBound](QuotientBound.lean), [QuotientEq](QuotientEq.lean), [MulLower](MulLower.lean), [MulPositive](MulPositive.lean), [PowPositive](PowPositive.lean) | 800 / 1600 |
| D08p | `Earlier.derive` | [Earlier](Earlier.lean), [Relabel](Relabel.lean), [CellRead](CellRead.lean), [EdgeRead](EdgeRead.lean) | 530 / 1060 |
| D08q | `Growth.growth, digits` | [Growth](Growth.lean), [PickDigit](PickDigit.lean), [Pack](Pack.lean) | 310 / 620 |
| D09a | `Digits.backward, Comparison.uniqueDigit` | [Digits](Digits.lean), [Comparison](Comparison.lean) | 520 / 1040 |
| D09b | `BlockUnique.derive` | [Order](Order.lean), [BlockBound](BlockBound.lean), [BlockOrder](BlockOrder.lean), [BlockView](BlockView.lean), [BlockUnique](BlockUnique.lean) | 500 / 1000 |
| D09c | `Nested.derive` | [Nested](Nested.lean), [ReadNested](ReadNested.lean) | 180 / 360 |
| D09d | `GraphLink.readNode` | [GraphNat](GraphNat.lean), [GraphForm](GraphForm.lean), [GraphMove](GraphMove.lean), [GraphLink](GraphLink.lean) | 430 / 860 |
| D09e | `LinkUnique and edge transport` | [LinkUnique](LinkUnique.lean), [Edge](Edge.lean), [EdgeShift](EdgeShift.lean) | 360 / 720 |
| D09f | `CellShape.derive` | [CellNodes](CellNodes.lean), [CellShape](CellShape.lean), [CellFrame](CellFrame.lean) | 370 / 740 |
| D09g | `CellTwin.uniqueDigit` | [CellMatch](CellMatch.lean), [CellSplit](CellSplit.lean), [CellTwin](CellTwin.lean) | 570 / 1140 |
| D09h | `ReadDigit.uniqueDigit` | [CellBlock](CellBlock.lean), [ReadDigit](ReadDigit.lean) | 300 / 600 |
| D10a | `AddOne.comparison` | [AddOne](AddOne.lean) | 160 / 320 |
| D10b | `Small.smallCode` | [SmallTerms](SmallTerms.lean), [CodeSize](CodeSize.lean), [SmallCode](SmallCode.lean) | 210 / 420 |
| D11a | `Canonical.convert` | [Canonical](Canonical.lean) | 200 / 400 |
| D11b | `View.applyCell` | [Views](Views.lean), [CellView](CellView.lean) | 180 / 360 |
| D11c | `View.readBound, View.showBound` | [Value](Value.lean), [BoundView](BoundView.lean) | 230 / 460 |
| D11d | `cells` | [Cells](Cells.lean) | 60 / 120 |
| D12 | `StepValue.generator` | [StepValue](StepValue.lean), [StepCell](StepCell.lean), [Generator](Generator.lean) | 180 / 360 |
| D13 | `Square.distrib` | [Forward](Forward.lean), [Distribute](Distribute.lean) | 330 / 660 |
| D14a | `GuardBounds.size` | [GuardBounds](GuardBounds.lean) | 120 / 240 |
| D14b | `Powers.comparePowers` | [Two](Two.lean), [PowerUnique](PowerUnique.lean) | 170 / 340 |
| D14c | `Powers.large` | [Large](Large.lean), [CompareSize](CompareSize.lean) | 150 / 300 |
| D15 | `Exclusion.noEarly` | [Reverse](Reverse.lean), [ReverseView](ReverseView.lean), [NoEarly](NoEarly.lean) | 240 / 480 |
| U1 | `inputs, upper` | [Assembly](Assembly.lean), [Audit](Audit.lean) | 120 / 240 |
