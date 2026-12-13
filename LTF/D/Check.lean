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
