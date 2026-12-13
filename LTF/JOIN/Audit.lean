import LTF.C.GeometryAssembly
import LTF.C.Readout.Audit
import LTF.UG4.Audit
import LTF.UP1.Audit
import LTF.G.RestrictionH5
import LTF.I.UniformStart
import LTF.I.References
import LTF.LA6.Audit
import LTF.LD.Audit
import LTF.LG2.Audit
import LTF.LV.Audit
import LTF.LW.Audit
import LTF.H6.SupplyEnd
import LTF.H6.Adjacent

/-! Applications across independently checked packages. The H5 tests are
kept separate from the current lower consumer. -/
namespace LTF.JOIN
open Laver.Arith

section Upper
open LTF.C.Hilbert
open LTF.C.Hilbert.C2.Geometry
open LTF.C.Hilbert.Readout.Consumer (CodeTail)

structure GeometryRest where
  limit : Rule seed limits
  includeLevels : Rule restricted inclusion
  restrictMap : Rule restricted elementarity
  readings : Rule ready Distribution.readings
  interpolate : Rule Before.input Before.needed
  agree : Rule Before.body Height.compatible

/-- Both presentations of the diagonal use the same graph names. -/
def geometry (g : GeometryRest) : C2.Geometry.Remaining where
  limit := g.limit
  includeLevels := g.includeLevels
  restrictMap := g.restrictMap
  readings := g.readings
  interpolate := g.interpolate
  agree := g.agree
  transport := UG4.transport

def critical : Rule system Stage.criticalData := UG4.critical generator

def upper (g : GeometryRest) (d : CodeTail) : B.UpperInput :=
  C2.Geometry.withTail (geometry g)
    (Readout.Consumer.viaTrees UP1.periodInputs d)

theorem checked (g : GeometryRest) (d : CodeTail) :
    B.check .zf (upper g d).tape (B.X.upper B.embedding B.sigmaHat) = true :=
  (upper g d).correct

theorem pure (g : GeometryRest) (d : CodeTail) :
    B.uses (upper g d).tape = [] :=
  B.pure_uses (B.check_iff.mp (checked g d)).1

theorem consume (g : GeometryRest) (d : CodeTail) : PA (.imp I.reflection ltSentence) :=
  I.upperFromZF (show I.FixedProof from ⟨upper g d⟩)

/-- The tape composition and tree composition both check against the
original matrix. No equality of proof codes is needed. -/
theorem tapes (d : CodeTail) :
    B.check .zf (Readout.Consumer.viaTapes UP1.periodInputs
      (Readout.Consumer.fill d)).val Readout.Consumer.literal = true :=
  Readout.Consumer.checkedReadout (Readout.Tape.ofOrbitInputs UP1.periodInputs)
    (Readout.Consumer.remaining (Readout.Consumer.tail (Readout.Consumer.fill d)))

example (a : UG4.Earlier) (d : CodeTail) :
    UG4.upper a UP1.periodInputs (Readout.Consumer.fill d) =
      Direct.withTail (U1.Geometry.segment (UG4.geometry a))
        (Readout.Consumer.viaTrees UP1.periodInputs d) := rfl
end Upper

section Regression
open LTF.Endpoint (a q r)
open LTF.I.EndUse (Chosen AtTrials PeriodStart)

/-- The old empty relation and the new diagonal coexist in the same PA context. -/
theorem comparison : Proof ([] : Context 8)
    (.and (.all (.all (.neg a.sim))) (.all (L1.Rows.rel 1 H6.a.sim 0 0))) :=
  Proof.pair LW.Obstruction.noComparison (H6.Adjacent.reflexive H6.stage)

theorem oldReading (current : Chosen) (trials : AtTrials) (fixed : PeriodStart) :
    r.Read :=
  I.EndUse.useAtH5 current trials fixed LA6.one

theorem oldInstance (h : LW.Inputs) (inc : a.Inclusion (r.qualified q)) (top : r.Top q a) :
    Proof r.context (.imp (I.Lines.table r.truth).instanceE (I.Lines.valid r.truth)) :=
  r.instanceE (G.Restriction.H5.atHeight h.domain (LW.visit h) h.forward h.reverse
    LG2.trim inc LV.inv top) LD.down Endpoint.FromL1.atBase

#check I.References.interpret
#print axioms I.References.interpret
#check LW.Obstruction.noOrder
#check LV.noMember
#check LD.atomicTest
#check H6.Pieces.implementationLower
#print axioms H6.Pieces.implementationLower
end Regression

#check geometry
#check critical
#check upper
#check consume
#check comparison
#check oldInstance
#check oldReading
#print axioms geometry
#print axioms critical
#print axioms checked
#print axioms pure
#print axioms consume
#print axioms tapes
#print axioms comparison
#print axioms oldInstance
#print axioms oldReading
end LTF.JOIN
