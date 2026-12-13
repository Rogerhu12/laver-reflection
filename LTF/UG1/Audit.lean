import LTF.UG1.Assembly
import LTF.UG1.Frame
import LTF.I.Assembly

/-! Field types, projection identities, the two checked tapes, and
the existing PA consumer of the conditional upper input. -/
namespace LTF.UG1.Audit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Laver.Arith

variable (rest : Remaining) (period : Arithmetic.OrbitInputs) (digits : Arithmetic.CodeInputs)

-- G01 to G07 have no remaining Lean arguments.
example : Geometry.Copy := LTF.UG1.copy
example : Rule Geometry.seed Geometry.limits := LTF.UG1.limit
example : Rule (conj Geometry.seed Geometry.limits) (Height.block [30,91] Geometry.layered) := LTF.UG1.levelsAt
example : Rule Geometry.layered (Height.block [92,53] Geometry.restricted) := LTF.UG1.maps
example : Rule Geometry.restricted Geometry.inclusion := LTF.UG1.includeLevels
example : Rule Geometry.restricted Geometry.elementarity := LTF.UG1.restrictMap
example : Rule Geometry.restricted (Geometry.escapes 53) := LTF.UG1.exitCut

-- The standalone check precedes all uses of the remaining fields.
example : Checked (Statement.specializes (fromB B.embedding.body)
    (Statement.backwards (Height.block Geometry.names
      (Height.block [30,91] (Height.block [92,53] Geometry.frame))))) := Frame.tape

#check Frame.correct
#check Frame.prf
#print axioms Frame.tree
#print axioms Frame.correct
#print axioms Frame.prf

-- Check the entire record even if a downstream consumer changes its projections.
example : Remaining → Geometry.Inputs := LTF.UG1.assemble
example : (LTF.UG1.assemble rest).copy = LTF.UG1.copy := rfl
example : (LTF.UG1.assemble rest).limit = LTF.UG1.limit := rfl
example : (LTF.UG1.assemble rest).levelsAt = LTF.UG1.levelsAt := rfl
example : (LTF.UG1.assemble rest).maps = LTF.UG1.maps := rfl
example : (LTF.UG1.assemble rest).includeLevels = LTF.UG1.includeLevels := rfl
example : (LTF.UG1.assemble rest).restrictMap = LTF.UG1.restrictMap := rfl
example : (LTF.UG1.assemble rest).exitCut = LTF.UG1.exitCut := rfl
example : (LTF.UG1.assemble rest).pool = rest.pool := rfl
example : (LTF.UG1.assemble rest).carrier = rest.carrier := rfl
example : (LTF.UG1.assemble rest).unit = rest.unit := rfl
example : (LTF.UG1.assemble rest).generator = rest.generator := rfl
example : (LTF.UG1.assemble rest).cover = rest.cover := rfl
example : (LTF.UG1.assemble rest).table = rest.table := rfl
example : (LTF.UG1.assemble rest).closure = rest.closure := rfl
example : (LTF.UG1.assemble rest).single = rest.single := rfl
example : (LTF.UG1.assemble rest).total = rest.total := rfl
example : (LTF.UG1.assemble rest).units = rest.units := rfl
example : (LTF.UG1.assemble rest).readings = rest.readings := rfl
example : (LTF.UG1.assemble rest).family = rest.family := rfl
example : (LTF.UG1.assemble rest).chooseG = rest.chooseG := rfl
example : (LTF.UG1.assemble rest).record = rest.record := rfl
example : (LTF.UG1.assemble rest).cleanStep = rest.cleanStep := rfl
example : (LTF.UG1.assemble rest).dirtyStep = rest.dirtyStep := rfl
example : (LTF.UG1.assemble rest).interpolate = rest.interpolate := rfl
example : (LTF.UG1.assemble rest).fill = rest.fill := rfl
example : (LTF.UG1.assemble rest).agree = rest.agree := rfl
example : (LTF.UG1.assemble rest).left = rest.left := rfl
example : (LTF.UG1.assemble rest).row = rest.row := rfl
example : (LTF.UG1.assemble rest).bounded = rest.bounded := rfl
example : (LTF.UG1.assemble rest).realized = rest.realized := rfl
example : (LTF.UG1.assemble rest).boundTrans = rest.boundTrans := rfl
example : (LTF.UG1.assemble rest).right = rest.right := rfl
example : (LTF.UG1.assemble rest).start = rest.start := rfl
example : (LTF.UG1.assemble rest).below = rest.below := rfl
example : (LTF.UG1.assemble rest).points = rest.points := rfl
example : (LTF.UG1.assemble rest).endpoints = rest.endpoints := rfl
example : (LTF.UG1.assemble rest).diagonalFree = rest.diagonalFree := rfl
example : (LTF.UG1.assemble rest).cutRows = rest.cutRows := rfl
example : (LTF.UG1.assemble rest).action = rest.action := rfl
example : (LTF.UG1.assemble rest).restrictDiagonal = rest.restrictDiagonal := rfl
example : (LTF.UG1.assemble rest).common = rest.common := rfl
example : (LTF.UG1.assemble rest).transport = rest.transport := rfl

example : Remaining → Checked Direct.segmentInput := LTF.UG1.segment
example : Arithmetic.OrbitInputs → Arithmetic.CodeInputs → Checked Direct.readout :=
  Arithmetic.readout
example : Remaining → Arithmetic.OrbitInputs → Arithmetic.CodeInputs → B.UpperInput :=
  LTF.UG1.upper

example : LTF.UG1.upper rest period digits =
    LTF.U1.upper (LTF.UG1.assemble rest) period digits := rfl

example : LTF.UG1.upper rest period digits =
    Direct.withTail (LTF.UG1.segment rest) (Arithmetic.readout period digits) := rfl

theorem checkedSegment : B.check .zf (LTF.UG1.segment rest).val
    (toB Direct.segmentInput) = true :=
  (LTF.UG1.segment rest).property

theorem checkedReadout : B.check .zf (Arithmetic.readout period digits).val
    (toB Direct.readout) = true :=
  (Arithmetic.readout period digits).property

theorem checkedInput : B.check .zf (LTF.UG1.upper rest period digits).tape
    (B.X.upper B.embedding B.sigmaHat) = true :=
  (LTF.UG1.upper rest period digits).correct

theorem consume (g : Remaining) (p : Arithmetic.OrbitInputs) (d : Arithmetic.CodeInputs) :
    PA (.imp I.reflection ltSentence) :=
  I.upperFromZF (show I.FixedProof from ⟨LTF.UG1.upper g p d⟩)

#check LTF.UG1.copy
#check LTF.UG1.limit
#check LTF.UG1.levelsAt
#check LTF.UG1.maps
#check LTF.UG1.includeLevels
#check LTF.UG1.restrictMap
#check LTF.UG1.exitCut
#check LTF.UG1.assemble
#check LTF.UG1.segment
#check LTF.UG1.upper
#check checkedInput
#check consume

#print axioms LTF.UG1.copy
#print axioms LTF.UG1.limit
#print axioms LTF.UG1.levelsAt
#print axioms LTF.UG1.maps
#print axioms LTF.UG1.includeLevels
#print axioms LTF.UG1.restrictMap
#print axioms LTF.UG1.exitCut
#print axioms LTF.UG1.assemble
#print axioms LTF.UG1.segment
#print axioms LTF.UG1.upper
#print axioms checkedSegment
#print axioms checkedReadout
#print axioms checkedInput
#print axioms consume

end LTF.UG1.Audit
