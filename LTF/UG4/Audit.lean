import LTF.UG4.Assembly
import LTF.U1.Audit

namespace LTF.UG4.Audit
open LTF.U1 LTF.U1.Geometry
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Descent (edge I R H A X)
open Stage (g elt mul)
open Height (D segments)

variable (a : Earlier) (p : Arithmetic.OrbitInputs) (d : Arithmetic.CodeInputs)

-- G33
example : Rule powers Right.start := (geometry a).start
example : (geometry a).start = start := rfl

-- G34
example : Rule powers Right.below := (geometry a).below
example : (geometry a).below = below := rfl

-- G35
example : Rule powers Right.points := (geometry a).points
example : (geometry a).points = points := rfl

-- G36
example : Rule powers Stage.endpoints := (geometry a).endpoints
example : (geometry a).endpoints = endpoints := rfl

-- G37
example : Rule carrierData Right.diagonalFree := (geometry a).diagonalFree
example : (geometry a).diagonalFree = diagonalFree := rfl

-- G38
example : Rule powers (ex Diagonal.cuts system) := (geometry a).cutRows
example : (geometry a).cutRows = Cuts.cutRows := rfl

-- G39
example : Rule system Diagonal.action := (geometry a).action
example : (geometry a).action = action a.generator := rfl

-- G40
example : Rule system Diagonal.restricts := (geometry a).restrictDiagonal
example : (geometry a).restrictDiagonal = restrictDiagonal := rfl

-- G41
example : Rule system Diagonal.common := (geometry a).common
example : (geometry a).common = common := rfl

-- G42
example : Rule system Diagonal.transport := (geometry a).transport
example : (geometry a).transport = LTF.UG4.transport := rfl

example : Rule system Stage.criticalData := Geometry.criticalStep (geometry a)
example : UG4.upper a p d = U1.upper (geometry a) p d := rfl

theorem checked : B.check .zf (UG4.upper a p d).tape
    (B.X.upper B.embedding B.sigmaHat) = true :=
  (UG4.upper a p d).correct

theorem consume (a : Earlier) (p : Arithmetic.OrbitInputs) (d : Arithmetic.CodeInputs) : Laver.Arith.PA (.imp LTF.I.reflection Laver.Arith.ltSentence) :=
  LTF.I.upperFromZF (show LTF.I.FixedProof from ⟨UG4.upper a p d⟩)

#print axioms LTF.UG4.start
#print axioms LTF.UG4.below
#print axioms LTF.UG4.points
#print axioms LTF.UG4.endpoints
#print axioms LTF.UG4.diagonalFree
#print axioms Cuts.cutRows
#print axioms LTF.UG4.action
#print axioms LTF.UG4.restrictDiagonal
#print axioms LTF.UG4.common
#print axioms LTF.UG4.transport
#check geometry
#check UG4.upper
#print axioms geometry
#print axioms checked
#print axioms consume

end LTF.UG4.Audit
