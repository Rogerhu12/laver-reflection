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
