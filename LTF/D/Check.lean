import LTF.D.Codec
import LTF.D.Stability
import LTF.D.Coordinates
import LTF.D.RecoverBlocks
import LTF.D.Shift
import LTF.D.OriginData
import LTF.D.ColumnMotion
import LTF.D.LastStep
import LTF.D.Meaning
import LTF.D.StrictBase
import LTF.D.ActionCut
import LTF.D.FixedBelow
import LTF.D.ActionDomain
import LTF.D.MonotoneAction
import LTF.D.ComposeAction
import LTF.D.Intertwine
import LTF.D.EdgeRules
import LTF.D.ImageColumn
import LTF.D.RunPower
import LTF.D.OrbitPowers
import LTF.D.LadderPair
import LTF.D.TargetDigits
import LTF.D.BlockIntro
import LTF.D.InternalTrial
import LTF.D.SupplyLink

open LTF.D

#check ladder_pair
#print axioms ladder_pair
#check PairAt.range
#print axioms PairAt.range
#check EligibleBy.range
#print axioms EligibleBy.range
#check e_lt_iff
#print axioms e_lt_iff
#check e_zero
#print axioms e_zero
#check Trial.moveRange
#print axioms Trial.moveRange
#check LT_trial_at
#print axioms LT_trial_at
#check LT_trial
#print axioms LT_trial

#check Code.read_pack
#print axioms Code.read_pack
#check Code.LT_code
#print axioms Code.LT_code
#check Internal.zeroProof
#print axioms Internal.zeroProof
#check Internal.restrictImp
#print axioms Internal.restrictImp

#check Internal.ltPower
#print axioms Internal.ltPower

#check Internal.action_eval
#print axioms Internal.action_eval
#check Internal.fixes_eval
#print axioms Internal.fixes_eval
#check Internal.takeSix
#print axioms Internal.sixthProof
#check Internal.Window.derive
#check Internal.Window.proof
#print axioms Internal.Window.proof

#check Internal.Supply.trial3
#check Internal.Supply.trial5
#check Internal.Supply.projectSupply
#check Internal.Supply.forWindow
#check Internal.Supply.forTriple
#print axioms Internal.Supply.rawWindow
#print axioms Internal.Supply.rawTriple
#print axioms Internal.Supply.trial5_eval

#check Internal.witnesses_eval
#print axioms Internal.witnesses_eval
#check Internal.eligible_eval
#print axioms Internal.eligible_eval
#check Internal.Supply.packAtLength
#print axioms Internal.Supply.packAtLength
#check Internal.Supply.packTrial
#print axioms Internal.Supply.packTrial
#check Internal.Supply.packTriple
#print axioms Internal.Supply.packTriple

#check Internal.entryStep
#check Internal.ltInside
#print axioms Internal.ltInside

#check Internal.boundary
#print axioms Internal.boundary
#check Internal.valueProof
#print axioms Internal.valueProof
#check Internal.ltAction
#print axioms Internal.ltAction

#check Internal.Supply.instantiate
#print axioms Internal.Supply.instantiate
#check Internal.narrowCert
#print axioms Internal.narrowCert
#check Internal.ltSegment
#print axioms Internal.ltSegment

#check Internal.preserveDivisibility
#print axioms Internal.preserveDivisibility
#check Internal.valuationStable
#check Internal.stabilityProof
#print axioms Internal.stabilityProof

#check Internal.divisionUnique
#print axioms Internal.divisionUnique
#check Internal.functionalRead
#print axioms Internal.uniquenessProof
#check Internal.Step.recursion
#print axioms Internal.Step.proof
#check Internal.Step.nextDerivation
#check Internal.Step.nextProof
#print axioms Internal.Step.nextProof

#check Internal.cyclicBelow
#print axioms Internal.cyclicBelow
#check Internal.downward
#print axioms Internal.downward
#check Internal.Step.identityEntry
#print axioms Internal.Step.zeroRowProof
#check Internal.Step.tableRise
#print axioms Internal.Step.riseProof
#check Internal.Step.zeroColumn
#print axioms Internal.Step.zeroColumnProof
#check Internal.Step.projectOne
#print axioms Internal.Step.firstProjectionProof

#check Internal.Projection.project
#check Internal.Projection.proof
#print axioms Internal.Projection.proof
#check Internal.Projection.persist
#check Internal.Projection.transferProof
#print axioms Internal.Projection.transferProof

#check Internal.Projection.extensionProof
#print axioms Internal.Projection.extensionProof

#check Internal.Block.readAppended
#print axioms Internal.Block.readAppended
#check Internal.Block.appendBound
#print axioms Internal.Block.appendBound
#check Internal.Block.preserveRead
#print axioms Internal.Block.proof

#check Internal.Path.appendRoute
#check Internal.Path.prolong
#check Internal.Path.proof
#print axioms Internal.Path.proof
#check Internal.Path.actualEq
#check Internal.Path.baseProof
#print axioms Internal.Path.baseProof

#check Internal.Path.heightBounds
#check Internal.Path.transitionAt
#check Internal.Path.coordinateProof
#print axioms Internal.Path.coordinateProof

#check Internal.Coordinates.beforeTop
#print axioms Internal.Coordinates.beforeTop
#check Internal.Coordinates.extract
#print axioms Internal.Coordinates.proof
#check Internal.Coordinates.takeBoth
#check Internal.Coordinates.atLength
#check Internal.Coordinates.toData
#print axioms Internal.Coordinates.toData
#check Internal.Coordinates.toWindow
#print axioms Internal.Coordinates.toWindow
#check Internal.Coordinates.toTriple
#print axioms Internal.Coordinates.toTriple

#check Internal.Coordinates.edgeGap
#print axioms Internal.Coordinates.edgeGap
#check Internal.Coordinates.edgeWitnesses
#print axioms Internal.Coordinates.edgeWitnesses
#check Internal.Coordinates.transportAt
#check Internal.Coordinates.fromEdges
#print axioms Internal.Coordinates.fromEdges
#check Internal.Coordinates.edgeData
#check Internal.Coordinates.edgeTrial
#print axioms Internal.Coordinates.edgeTrial
#check Internal.Coordinates.edgeWindow
#print axioms Internal.Coordinates.edgeWindow
#check Internal.Coordinates.edgeTriple
#print axioms Internal.Coordinates.edgeTriple
#check Internal.Step.shiftValue
#print axioms Internal.Step.shiftProofPA

#check Internal.Coordinates.fixedShift
#print axioms Internal.Coordinates.fixedShift
#check Internal.Coordinates.familySub
#print axioms Internal.Coordinates.familySub
#check Internal.Coordinates.baseReads
#print axioms Internal.Coordinates.baseReads
#check Internal.Coordinates.endReads
#print axioms Internal.Coordinates.endReads
#check Internal.Coordinates.targetRead
#print axioms Internal.Coordinates.targetRead
#check Internal.Coordinates.collect6
#print axioms Internal.Coordinates.collect6
#check Internal.Coordinates.recoverBlocks
#print axioms Internal.Coordinates.recoverBlocks
#check Internal.Coordinates.blockData
#print axioms Internal.Coordinates.blockData
#check Internal.Coordinates.blockTrial
#print axioms Internal.Coordinates.blockTrial
#check Internal.Coordinates.blockWindow
#print axioms Internal.Coordinates.blockWindow
#check Internal.Coordinates.blockTriple
#print axioms Internal.Coordinates.blockTriple

#check Internal.Exact.singleProof
#print axioms Internal.Exact.singleProof
#check Internal.Exact.firstImage
#print axioms Internal.Exact.firstImage
#check Internal.Exact.originProof
#print axioms Internal.Exact.originProof
#check Internal.Exact.anchoredProof
#print axioms Internal.Exact.anchoredProof
#check Internal.Exact.motionProof
#print axioms Internal.Exact.motionProof
#check Internal.Exact.columnProof
#print axioms Internal.Exact.columnProof

#check Internal.Projection.zeroTest
#print axioms Internal.Projection.zeroTest
#check Internal.Exact.midpointIff
#print axioms Internal.Exact.midpointIff
#check Internal.Exact.halfProof
#print axioms Internal.Exact.halfProof
#check Internal.Exact.atImage
#print axioms Internal.Exact.atImage
#check Internal.Exact.lastProof
#print axioms Internal.Exact.lastProof

#check Internal.Step.earlyZeroProof
#print axioms Internal.Step.earlyZeroProof
#check Internal.Step.complementProof
#print axioms Internal.Step.complementProof
#check Internal.Step.doubleZero
#print axioms Internal.Step.doubleZero
#check Internal.Step.midpointZero
#print axioms Internal.Step.midpointZero
#check Internal.Step.middleProof
#print axioms Internal.Step.middleProof
#check Internal.Block.collectDigits
#print axioms Internal.Block.collectDigits
#check Internal.Step.rowCover
#print axioms Internal.Step.rowCover
#check Internal.Step.distribEq
#print axioms Internal.Step.distribEq
#check Internal.Step.upperProduct
#print axioms Internal.Step.upperProduct
#check Internal.Step.graphCode
#print axioms Internal.Step.graphCode
#check Internal.Step.graphValid
#print axioms Internal.Step.graphValid
#check Internal.Step.lowerProof
#print axioms Internal.Step.lowerProof
#check Internal.Exact.levelsProof
#print axioms Internal.Exact.levelsProof
#check Internal.Exact.strictColumn
#print axioms Internal.Exact.strictColumn
#check Internal.Exact.baseProof
#print axioms Internal.Exact.baseProof

#check Internal.Exact.byRow
#print axioms Internal.Exact.rowCutProof

#check Internal.Exact.fixedBelow
#check Internal.Exact.fixedDivisor
#check Internal.Exact.nondecreasing
#check Internal.Exact.atCritical
#print axioms Internal.Exact.criticalProof
#print axioms Internal.Exact.nondecreasing
#print axioms Internal.Exact.fixedDivisor

#check Internal.Step.minZero
#print axioms Internal.Step.minZero
#check Internal.Step.zeroIffMultiple
#print axioms Internal.Step.zeroIffMultiple
#check Internal.Step.leastPeriodProof
#print axioms Internal.Step.leastPeriodProof
#check Internal.Step.dvdByValue
#print axioms Internal.Step.dvdByValue
#check Internal.Step.residueAtValue
#print axioms Internal.Step.residueAtValue
#check Internal.Step.zeroOfRepeatGap
#print axioms Internal.Step.zeroOfRepeatGap
#check Internal.Step.distinctPowers
#print axioms Internal.Step.distinctPowers
#check Internal.Exact.actSpec
#print axioms Internal.Exact.actSpec
#check Internal.Exact.actionStrict
#print axioms Internal.Exact.actionStrict
#check Internal.Exact.realizedBelow
#print axioms Internal.Exact.realizedBelow
#check Internal.Exact.fixLift
#print axioms Internal.Exact.fixLift
#check Internal.Step.compositionProof
#print axioms Internal.Step.compositionProof
#check Internal.Exact.composeActionProof
#print axioms Internal.Exact.composeActionProof
#check Internal.Exact.intertwine
#print axioms Internal.Exact.intertwine

#check Internal.Exact.imageBound
#print axioms Internal.Exact.imageBound
#check Internal.Exact.beforeEdge
#print axioms Internal.Exact.beforeEdge
#check Internal.Exact.readGuard
#print axioms Internal.Exact.readGuard
#check Internal.Exact.mapColumn
#print axioms Internal.Exact.mapColumn
#check Internal.Exact.mapFamily
#print axioms Internal.Exact.mapFamily
#check Internal.Exact.chainFamily
#print axioms Internal.Exact.chainFamily
#check Internal.Exact.mapEdge
#print axioms Internal.Exact.mapEdge
#check Internal.Exact.chainEdge
#print axioms Internal.Exact.chainEdge
#check Internal.Exact.mapProof
#print axioms Internal.Exact.mapProof
#check Internal.Exact.transProof
#print axioms Internal.Exact.transProof

#check Internal.Full.collectDigits
#print axioms Internal.Full.collectDigits
#check Internal.Exact.imageTotal
#print axioms Internal.Exact.imageTotal
#check Internal.Exact.imageColumn
#print axioms Internal.Exact.imageColumn
#check Internal.Exact.imageProof
#print axioms Internal.Exact.imageProof

#check Internal.Exact.RunStep.result
#print axioms Internal.Exact.RunStep.result
#check Internal.Exact.powerAll
#print axioms Internal.Exact.powerAll
#check Internal.Exact.powerProof
#print axioms Internal.Exact.powerProof

#check Internal.Exact.firstShift
#print axioms Internal.Exact.firstShift
#check Internal.Exact.poweredBaseProof
#print axioms Internal.Exact.poweredBaseProof

#check Internal.Exact.suffixProof
#print axioms Internal.Exact.suffixProof
#check Internal.Exact.Precompose.keepPrefix
#print axioms Internal.Exact.Precompose.keepPrefix
#check Internal.Exact.DoubleStep.result
#print axioms Internal.Exact.DoubleStep.result
#check Internal.Exact.JumpData.reach
#print axioms Internal.Exact.JumpData.reach
#check Internal.Exact.JumpData.edge
#print axioms Internal.Exact.JumpData.edge
#check Internal.Exact.jumpProof
#print axioms Internal.Exact.jumpProof
#check Internal.Exact.roomFrom
#print axioms Internal.Exact.roomFrom
#check Internal.Exact.getRung
#print axioms Internal.Exact.getRung
#check Internal.Exact.sumTransport
#print axioms Internal.Exact.sumTransport
#check Internal.Exact.LadderData.liftPair
#print axioms Internal.Exact.LadderData.liftPair

#check Internal.Exact.LadderData.adjacent
#print axioms Internal.Exact.LadderData.adjacent
#check Internal.Exact.LadderData.span
#print axioms Internal.Exact.LadderData.span
#check Internal.Exact.LadderData.moveTarget
#print axioms Internal.Exact.LadderData.moveTarget
#check Internal.Exact.collectTargets
#print axioms Internal.Exact.collectTargets

#check Internal.Exact.LadderData.track
#print axioms Internal.Exact.LadderData.track
#check Internal.Exact.LadderData.chooseP
#print axioms Internal.Exact.LadderData.chooseP
#check Internal.Exact.LadderData.verify
#print axioms Internal.Exact.LadderData.verify
#check Internal.Exact.putBlocks
#print axioms Internal.Exact.putBlocks
#check Internal.Exact.LadderData.fromBands
#print axioms Internal.Exact.LadderData.fromBands

#check Internal.Exact.fromOrbit
#print axioms Internal.Exact.fromOrbit
#check Internal.Exact.fromLength
#print axioms Internal.Exact.fromLength
#check Internal.Exact.blocksProof
#print axioms Internal.Exact.blocksProof

#check (LTF.D.coordinates : Laver.Arith.PA Internal.Supply.dataSentence)
#print axioms LTF.D.coordinates
#check (LTF.D.supply : Laver.Arith.PA Internal.Supply.supply)
#print axioms LTF.D.supply
#check (LTF.D.supplyTriple : Laver.Arith.PA Internal.Supply.supply5)
#print axioms LTF.D.supplyTriple

#check Internal.Supply.dataProof
#print axioms Internal.Supply.dataProof
#check Internal.Supply.trialProof
#print axioms Internal.Supply.trialProof
#check Internal.Supply.windowProof
#print axioms Internal.Supply.windowProof
#check Internal.Supply.tripleProof
#print axioms Internal.Supply.tripleProof
#check Internal.Supply.jointSupply
#print axioms Internal.Supply.jointSupply
#check LTF.D.planLower
#print axioms LTF.D.planLower
#check LTF.D.groupedLower
#print axioms LTF.D.groupedLower
