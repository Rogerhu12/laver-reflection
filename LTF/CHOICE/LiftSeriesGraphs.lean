import LTF.CHOICE.LiftSeriesData

/-! Reading membership and graph lookup uniformly over the coded
series. The code of the graph itself need not be unique. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.A.Model LTF.RULES LTF.DESCENT
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}

namespace Series

def Coded (w : World M X) (f : M → X) :=
  Definable₂ (fun i j => f i = w.read j)

variable {f : M → X}

theorem Coded.member (h : Coded w f) :
    Definable₂ (fun i x => w.mem (w.read x) (f i)) := by
  have e (i x : M) : w.mem (w.read x) (f i) ↔
      ∃ j, f i = w.read j ∧ w.mem (w.read x) (w.read j) := by
    constructor
    · intro k
      exact ⟨w.quote (f i),by rw [w.read_quote],by rwa [w.read_quote]⟩
    rintro ⟨j,a,b⟩
    rwa [a]
  simp only [Definable₂,e]
  apply dp_ex
  apply dp_and
  · apply app₂ h <;> definable
  apply app₂ w.memDef <;> definable

theorem Coded.graph (h : Coded w f) :
    Definable₃ (fun i x y => Reads w.mem (f i) (w.read x) (w.read y)) := by
  simp only [Definable₃,Reads,GroundCode.exRead w]
  apply dp_ex
  apply dp_and
  · apply app₂ h.member <;> definable
  apply app₃ (GroundCode.pairDef w) <;> definable

structure Coding (U : Series w) : Prop where
  base : Coded w (fun i => (U.pos i).base)
  order : Coded w (fun i => (U.pos i).graph)
  down : Coded w U.cuts
  maps : Coded w U.maps

end Series
#print axioms Series.Coded.graph
end LTF.CHOICE.Lift
