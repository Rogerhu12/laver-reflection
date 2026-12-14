import LTF.C.C2Audit
import LTF.C.AppliedCut
import LTF.C.RankCut
import LTF.C.Readout.Bundle
import LTF.C.Readout.Half
import LTF.C.Readout.Witness
import LTF.C.Witness
import LTF.C.LevelQuery
import LTF.C.StrictTail
import LTF.C.Growth
import LTF.C.Endpoint
import LTF.C.ChainTail
import LTF.C.NoCycles
import LTF.C.Atom
import LTF.C.RankStep
import LTF.C.Cut
import LTF.C.Squares
import LTF.C.Reduction
import LTF.C.LocalProduct
import LTF.C.Stage
import LTF.C.RankRule
import LTF.C.Height
import LTF.C.Right
import LTF.C.Reflection
import LTF.C.DescentProof
import LTF.C.Alignment
import LTF.C.Restriction
import LTF.C.Upper

namespace LTF.C
open World
#check World.eGraph_iff
#check World.test_iff
#check World.smallPure
#check Frame.interpolate
#check Frame.algebra
#check Valid.transfer
#check Witness.right_survives
#check World.upper_model
#check World.upper_sigma_eval
#print axioms World.test_iff
#print axioms Frame.interpolate
#print axioms Frame.distrib
#print axioms Witness.right_survives
#print axioms World.upper_model
#print axioms World.upper_cert
#print axioms World.upper_sigma_eval
#check Statement.model
#check Statement.target_closed
#check Statement.target_model
#check Hilbert.Restriction.graphAgreement
#check Hilbert.Restriction.traceAgreement
#check Hilbert.criticalDiagonal
#check Statement.toGenerator
#check Statement.adapt
#print axioms Statement.target_model
#print axioms Hilbert.Restriction.graphAgreement
#print axioms Hilbert.Restriction.traceAgreement
#print axioms Hilbert.criticalDiagonal
#print axioms Statement.toGenerator
#print axioms Statement.adapt
#check Hilbert.Descent.containsUnit
#print axioms Hilbert.Descent.containsUnit
#check Hilbert.Height.fromInterpolation
#check Hilbert.Height.unitFromInterpolation
#check Hilbert.Reflection.transfer
#check Hilbert.Induction.guardedProof
#check Hilbert.Right.rightSurvives
#print axioms Hilbert.Height.fromInterpolation
#print axioms Hilbert.Height.unitFromInterpolation
#print axioms Hilbert.Reflection.transfer
#print axioms Hilbert.Induction.guardedProof
#print axioms Hilbert.Right.rightSurvives
#check Hilbert.RankRule.uniqueness
#check Hilbert.Diagonal.firstDiagonal
#check Hilbert.Orbit.deriveNatural
#check Hilbert.Stage.forget
#check Hilbert.Stage.combine
#print axioms Hilbert.RankRule.uniqueness
#print axioms Hilbert.Diagonal.firstDiagonal
#print axioms Hilbert.Orbit.deriveNatural
#print axioms Hilbert.Stage.forget
#print axioms Hilbert.Stage.combine
#check Hilbert.Lift.commute
#check Hilbert.PairExt.compare
#check Hilbert.Distribution.derive
#check Hilbert.LocalProduct.reduce
#check Hilbert.LocalProduct.combine
#print axioms Hilbert.Lift.commute
#print axioms Hilbert.PairExt.compare
#print axioms Hilbert.Distribution.derive
#print axioms Hilbert.LocalProduct.reduce
#print axioms Hilbert.LocalProduct.combine
#check Hilbert.HeightInduction.derive
#check Hilbert.Reduction.reduce
#check Hilbert.Reduction.combine
#print axioms Hilbert.HeightInduction.derive
#print axioms Hilbert.Reduction.reduce
#print axioms Hilbert.Reduction.combine
#check Hilbert.Squares.fromAlgebra
#print axioms Hilbert.Squares.fromAlgebra
#check Hilbert.Cut.escape
#print axioms Hilbert.Cut.escape
#check Hilbert.Alpha.sound
#print axioms Hilbert.Alpha.sound
#check Hilbert.EntryCanon.canonical
#print axioms Hilbert.EntryCanon.canonical
#check Hilbert.ChainTail.triples
#print axioms Hilbert.ChainTail.triples
#check Hilbert.Atom.square
#print axioms Hilbert.Atom.square
#check Hilbert.RankStep.rankStep
#print axioms Hilbert.RankStep.rankStep
#check Hilbert.NoCycles.noLoop
#print axioms Hilbert.NoCycles.noLoop
#check Hilbert.NoCycles.noTwo
#print axioms Hilbert.NoCycles.noTwo
#check Hilbert.RankBridge.rule
#check Hilbert.RankBridge.level
#check Hilbert.SuccTrans.transfer
#check Hilbert.Endpoint.derive
#print axioms Hilbert.Endpoint.derive
#print axioms Hilbert.Endpoint.low
#print axioms Hilbert.Endpoint.high
#check Hilbert.NatTrans.derive
#print axioms Hilbert.NatTrans.derive
#check Hilbert.CriticalMove.up
#print axioms Hilbert.CriticalMove.up
#check Hilbert.InitialIndex.derive
#print axioms Hilbert.InitialIndex.derive
#check Hilbert.Predecessor.derive
#print axioms Hilbert.Predecessor.derive
#check Hilbert.Growth.derive
#print axioms Hilbert.Growth.derive
#check Hilbert.Motion.members
#print axioms Hilbert.Motion.members
#check Hilbert.StrictTail.derive
#check Hilbert.StrictTail.closedProof
#print axioms Hilbert.StrictTail.closedProof
#check Hilbert.RankPair.derive
#check Hilbert.LimitPair.fromLimit
#check Hilbert.LevelQuery.closedProof
#check Hilbert.LevelQuery.domain
#check Hilbert.LevelQuery.target
#print axioms Hilbert.LevelQuery.closedProof
#print axioms Hilbert.LevelQuery.domain
#print axioms Hilbert.LevelQuery.target
end LTF.C

#check LTF.C.Hilbert.Direct.withStages
#print axioms LTF.C.Hilbert.Direct.withStages
#check LTF.C.Hilbert.Direct.lastRows
#print axioms LTF.C.Hilbert.Direct.lastRows
#check LTF.C.Hilbert.Motion.growPrf
#print axioms LTF.C.Hilbert.Motion.growPrf
#check LTF.C.Hilbert.OpenB.domainPairPrf
#print axioms LTF.C.Hilbert.OpenB.domainPairPrf
#check LTF.C.Hilbert.OpenB.targetPairPrf
#print axioms LTF.C.Hilbert.OpenB.targetPairPrf
#check LTF.C.Hilbert.Motion.strictPrf
#print axioms LTF.C.Hilbert.Motion.strictPrf
#check LTF.C.Hilbert.FixedMotion.dataPrf
#print axioms LTF.C.Hilbert.FixedMotion.dataPrf
#check LTF.C.Hilbert.InternalCut.dataPrf
#print axioms LTF.C.Hilbert.InternalCut.dataPrf
#check LTF.C.Hilbert.AppliedCut.dataPrf
#print axioms LTF.C.Hilbert.AppliedCut.dataPrf
#check LTF.C.Hilbert.AppliedCut.consume
#print axioms LTF.C.Hilbert.AppliedCut.consume
#check LTF.C.Hilbert.WitnessTransfer.derivePrf
#print axioms LTF.C.Hilbert.WitnessTransfer.derivePrf
#check LTF.C.Hilbert.RankCut.derivePrf
#print axioms LTF.C.Hilbert.RankCut.derivePrf
#check LTF.C.Hilbert.Readout.Bundle.tape
#print axioms LTF.C.Hilbert.Readout.Bundle.tape
#check LTF.C.Hilbert.Readout.Bundle.verified
#print axioms LTF.C.Hilbert.Readout.Bundle.verified
