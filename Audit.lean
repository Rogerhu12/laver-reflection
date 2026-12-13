import LTF.A.Check
import LTF.A.Diagonal
import LTF.A.DirectBridge
import LTF.A.GroundRFN
import LTF.A.Readback
import LTF.B.Audit
import LTF.B.Classify
import LTF.C.Audit
import LTF.C.C2
import LTF.C.Readout.Bundle
import LTF.C.Readout.Half
import LTF.C.Readout.Witness
import LTF.D.Check
import LTF.E.Check
import LTF.F.Check
import LTF.G.Check
import LTF.G.RestrictionUnit
import LTF.G.UnitIterate
import LTF.G.UnitOrbit
import LTF.G.UnitVisit
import LTF.H.ReadTruth
import LTF.H.Substitution
import LTF.I.Audit
import LTF.Integration.Assembly
import LTF.Integration.Records
import LTF
import Lean

open Laver

#print axioms exists_unique
#print axioms least_shift
#print axioms project
#print axioms rowPeriod_double
#print axioms act_spec
#print axioms act_intertwine
#print axioms fix_lift
#print axioms R_iff_iter
#print axioms R_period
#print axioms LT_fixed_row
#print axioms LT_iff_CL
#print axioms LT_iff_nonzero
#print axioms Certificate.cert_iff
#print axioms Arith.ltSentence_correct
#print axioms Descending.return_power
#print axioms Descending.upper_of_critical
#print axioms Columns.LT_synchronous

#check Arith.ltSentence_correct
#check Descending.upper_of_critical
#check LT_iff_CL
#check Columns.LT_synchronous

#print axioms Arith.Form.eval_sub
#print axioms Arith.Proof.sound
#print axioms Arith.Reflection.upper
#print axioms Arith.Reflection.transfer
#print axioms Arith.Reflection.lower
#print axioms Arith.Reflection.assemble
#check Arith.Reflection.assemble
#print axioms Arith.Reflection.assemble_two
#check Arith.Reflection.assemble_two

#check LTF.A.Outer.truthEquation
#print axioms LTF.A.Outer.truthEquation
#check LTF.A.Outer.substituteFixed
#print axioms LTF.A.Outer.substituteFixed
#check LTF.B.generator_PA
#print axioms LTF.B.generator_PA
#check LTF.B.prfTE_spec
#print axioms LTF.B.prfTE_spec
#check LTF.C.Hilbert.Direct.assemble
#print axioms LTF.C.Hilbert.Direct.assemble
#check LTF.B.Integration.direct
#print axioms LTF.B.Integration.direct
#check LTF.B.Integration.generate
#print axioms LTF.B.Integration.generate
#check LTF.E.FGConsumer.Names.rawGraph
#print axioms LTF.E.FGConsumer.Names.rawGraph
#check LTF.F.Joint.lower
#print axioms LTF.F.Joint.lower
#check LTF.G.Arena.fromRecords
#print axioms LTF.G.Arena.fromRecords
#check LTF.I.upperFromZF
#print axioms LTF.I.upperFromZF
#check LTF.I.assemble
#print axioms LTF.I.assemble
#check LTF.I.assembleAll
#print axioms LTF.I.assembleAll
#check LTF.I.Direct.first_return
#print axioms LTF.I.Direct.first_return
#check LTF.I.Direct.target_iff
#print axioms LTF.I.Direct.target_iff

#check LTF.C.Hilbert.Direct.withTail
#print axioms LTF.C.Hilbert.Direct.withTail
#check LTF.I.Input.upper
#print axioms LTF.I.Input.upper
#check LTF.I.Input.assembled
#print axioms LTF.I.Input.assembled
#check LTF.I.Histories.fromTests
#print axioms LTF.I.Histories.fromTests
#check LTF.B.Integration.fromPieces
#print axioms LTF.B.Integration.fromPieces
#check LTF.B.Integration.throughScan
#print axioms LTF.B.Integration.throughScan

#check LTF.A.Outer.instance_total
#print axioms LTF.A.Outer.instance_total
#check LTF.A.Outer.instance_unique
#print axioms LTF.A.Outer.instance_unique
#check LTF.A.Outer.instance_closed
#print axioms LTF.A.Outer.instance_closed
#check LTF.A.Outer.instance_of_shape
#print axioms LTF.A.Outer.instance_of_shape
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
#check LTF.I.ordinary_check
#print axioms LTF.I.ordinary_check
#check LTF.I.backend_check
#print axioms LTF.I.backend_check
#check LTF.I.instance_check
#print axioms LTF.I.instance_check
#check LTF.I.Lines.conclude
#print axioms LTF.I.Lines.conclude

#check LTF.B.classify
#print axioms LTF.B.classify
#check LTF.C.Hilbert.FixedMotion.dataPrf
#print axioms LTF.C.Hilbert.FixedMotion.dataPrf
#check LTF.C.Hilbert.InternalCut.dataPrf
#print axioms LTF.C.Hilbert.InternalCut.dataPrf
#check LTF.C.Hilbert.AppliedCut.dataPrf
#print axioms LTF.C.Hilbert.AppliedCut.dataPrf
#check LTF.C.Hilbert.AppliedCut.consume
#print axioms LTF.C.Hilbert.AppliedCut.consume
#check LTF.G.UnitPA.Coded.unit
#print axioms LTF.G.UnitPA.Coded.unit
#check LTF.G.UnitPA.Coded.top
#print axioms LTF.G.UnitPA.Coded.top
#check LTF.G.UnitPA.Coded.active_row
#print axioms LTF.G.UnitPA.Coded.active_row
#check LTF.G.UnitPA.Coded.visit_eval
#print axioms LTF.G.UnitPA.Coded.visit_eval
#check LTF.H.formation
#print axioms LTF.H.formation
#check LTF.I.Direct.target_iff LTF.H.formation
#check (LTF.B.classify : LTF.I.Lines.Classify)

#check LTF.D.Internal.Projection.extensionProof
#print axioms LTF.D.Internal.Projection.extensionProof
#check LTF.D.Internal.Coordinates.edgeTriple
#print axioms LTF.D.Internal.Coordinates.edgeTriple
#check LTF.D.Internal.Coordinates.reduceEdges
#print axioms LTF.D.Internal.Coordinates.reduceEdges
#check LTF.D.Internal.Exact.halfProof
#print axioms LTF.D.Internal.Exact.halfProof
#check LTF.D.Internal.Exact.lastProof
#print axioms LTF.D.Internal.Exact.lastProof
#check LTF.F.Joint.Decode.bySchedule
#print axioms LTF.F.Joint.Decode.bySchedule
#check LTF.F.Joint.Decode.useLength
#print axioms LTF.F.Joint.Decode.useLength
#check LTF.F.Joint.Decode.finiteWitness
#print axioms LTF.F.Joint.Decode.finiteWitness
#check LTF.F.Joint.Decode.finish
#print axioms LTF.F.Joint.Decode.finish
#check LTF.H.substitution
#print axioms LTF.H.substitution
#check LTF.C.Hilbert.WitnessTransfer.derivePrf
#print axioms LTF.C.Hilbert.WitnessTransfer.derivePrf
#check LTF.C.Hilbert.RankCut.derivePrf
#print axioms LTF.C.Hilbert.RankCut.derivePrf
#check LTF.I.Direct.target_iff LTF.H.formation LTF.H.substitution
#check LTF.F.Joint.Decode.finish (check := LTF.B.classify)
#check LTF.I.assembleAll (checks := LTF.B.classify)

#check LTF.A.Direct.formation
#print axioms LTF.A.Direct.formation
#check LTF.A.Direct.substitution
#print axioms LTF.A.Direct.substitution
#check LTF.E.Coded.make
#print axioms LTF.E.Coded.make
#check LTF.E.Coded.time
#print axioms LTF.E.Coded.time
#check LTF.E.Coded.decision
#print axioms LTF.E.Coded.decision
#check LTF.E.Coded.qualify
#print axioms LTF.E.Coded.qualify
#check LTF.E.Coded.standard
#print axioms LTF.E.Coded.standard
#check (LTF.A.Direct.formation : LTF.I.Direct.Formation LTF.I.Direct.implementation LTF.I.Direct.independent)
#check (LTF.A.Direct.substitution : LTF.I.Direct.Substitution LTF.I.Direct.implementation LTF.I.Direct.independent)
#check LTF.A.Direct.target_iff_of_remaining LTF.H.formation LTF.H.substitution

#check LTF.H.readTruth
#print axioms LTF.H.readTruth
#check LTF.H.readTruthRev
#print axioms LTF.H.readTruthRev
#check LTF.A.Direct.target_iff_of_remaining LTF.H.formation LTF.H.substitution (ht := LTF.H.readTruth) (it := LTF.H.readTruthRev)

#check LTF.C.Hilbert.C2.reducePrf
#print axioms LTF.C.Hilbert.C2.reducePrf
#check LTF.C.Hilbert.C2.finish
#print axioms LTF.C.Hilbert.C2.finish
#check LTF.C.Hilbert.C2.withTail
#print axioms LTF.C.Hilbert.C2.withTail
#check LTF.C.Hilbert.PointSequence.dataPrf
#print axioms LTF.C.Hilbert.PointSequence.dataPrf
#check LTF.C.Hilbert.Readout.Bundle.tape
#print axioms LTF.C.Hilbert.Readout.Bundle.tape
#check LTF.C.Hilbert.Readout.Bundle.verified
#print axioms LTF.C.Hilbert.Readout.Bundle.verified
#check LTF.D.Internal.Coordinates.blockTriple
#print axioms LTF.D.Internal.Coordinates.blockTriple
#check LTF.D.Internal.Exact.strictColumn
#print axioms LTF.D.Internal.Exact.strictColumn
#check LTF.D.Internal.Exact.baseProof
#print axioms LTF.D.Internal.Exact.baseProof
#check LTF.D.Internal.Exact.levelsProof
#print axioms LTF.D.Internal.Exact.levelsProof
#check LTF.G.Restriction.selected_unit
#print axioms LTF.G.Restriction.selected_unit
#check LTF.G.Restriction.selected_full
#print axioms LTF.G.Restriction.selected_full
#check LTF.G.Restriction.top
#print axioms LTF.G.Restriction.top
#check LTF.G.Restriction.full_top
#print axioms LTF.G.Restriction.full_top
#check LTF.D.Internal.Coordinates.blockData
#print axioms LTF.D.Internal.Coordinates.blockData

/- The selected declarations above show the mathematical interfaces.
   Check all safe declarations reachable through the imported project modules,
   including private helpers and declarations generated by the elaborator. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut nModules : Nat := 0
  let mut nDecls : Nat := 0
  let mut nTheorems : Nat := 0
  let mut reported : NameSet := {}
  for modName in env.allImportedModuleNames, md in env.header.moduleData do
    unless (`LT).isPrefixOf modName || (`LTF).isPrefixOf modName do continue
    nModules := nModules + 1
    for decl in md.constNames do
      let some info := env.find? decl | throwError "Missing declaration {decl} in {modName}"
      if info.isUnsafe then continue
      nDecls := nDecls + 1
      if info.isTheorem then nTheorems := nTheorems + 1
      for axName in (← collectAxioms decl) do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axName do
          throwError "Unexpected axiom {axName} in {modName} via {decl}"
        reported := reported.insert axName
  if nModules < 555 || nTheorems == 0 then throwError "Incomplete project audit"
  logInfo m!"Checked {nModules} modules, {nDecls} safe declarations, {nTheorems} theorems. Axioms {reported.toList}"
