import LTF.I.Assembly
import LTF.Integration.FixedTape
import LTF.Integration.Readback
import LTF.Integration.Generate

/- Optional refinement at the joint C/B interface. Both arguments
are pure-ZF tape checks, before introducing the embedding scheme. -/
namespace LTF.I.Input
open LTF.C.Hilbert
open Laver.Arith

def Geometry : Prop := Nonempty (Checked Direct.geometry)
def Arithmetic : Prop := Nonempty (Checked Direct.arithmetic)

theorem tape (g : Geometry) (a : Arithmetic) : FixedProof := by
  obtain ⟨geo⟩ := g
  obtain ⟨cert⟩ := a
  exact ⟨Direct.assemble geo cert⟩

theorem upper (g : Geometry) (a : Arithmetic) : PA (.imp reflection ltSentence) :=
  upperFromZF (tape g a)

theorem assembled (p : Plan) (g : Geometry) (a : Arithmetic) (d : Coordinates)
    (extend : p.Extend) (zero : p.Zero) (move : p.Move) (tail : p.Tail)
    (matrix : p.Matrix) (names : p.Names) (initial : p.Initial) : target :=
  LTF.I.assemble p (tape g a) d extend zero move tail matrix names initial

end LTF.I.Input

/- Further specialization to F's trial histories. This test preserves
the original assignment and imposes no standardness restriction. -/
namespace LTF.I.Histories
open Laver.Arith
open F.Joint

theorem fromTests (item : Form 5) (test : Form 8) (c : FixedProof) (d : Coordinates)
    (extend : (Decode.plan item test).Extend)
    (history : Decode.Histories item test) (eligible : Decode.Eligible item test)
    (roots : Decode.Roots item test) (steps : Decode.Steps item test) : target :=
  assemble (Decode.plan item test) c d extend (zero item test) (move item test)
    (Decode.tail item test history) (Decode.matrix item test roots steps)
    (Decode.names item test history eligible) (Decode.initial item test)

end LTF.I.Histories

/-! Endpoints using the same proof checker and translation. -/
namespace LTF.B.Integration
open LTF.C.Hilbert Laver.Arith

theorem sameBackend : backend = I.fixedBackend := rfl

theorem onInput (c : UpperInput) :
    PA (A.Outer.GraphRun I.fixedBackend (dGraph c)) := run c

theorem fromPieces (h : Checked Direct.geometry) (j : Checked Direct.arithmetic) :
    PA (A.Outer.Generated I.fixedBackend) :=
  A.Outer.generated_of_graph I.fixedBackend _ (onInput (Direct.assemble h j))

theorem throughScan (c : UpperInput) : PA (A.Outer.Generated I.fixedBackend) :=
  I.Scan.generated c A.Outer.substituteFixed

end LTF.B.Integration
