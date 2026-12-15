import LTF.CHOICE.LiftEndpoints
import LTF.CHOICE.CollapseSuccessor

/-! The regular height at a limit stage, computed in the extension
itself in the inverse case. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
namespace Frame
open Collapse
variable {F : B.Frame N s} {d γ : X} {G : L.Cond → Prop}

def Height (S : Base r) (J : L.Context G) (γ : X) (d : J.Universe) :=
  (StrongAt S γ ∧ d = J.check S γ) ∨
    (¬ StrongAt S γ ∧ Successor J.mem (J.check S γ) d)

namespace Reaches
variable (h : F.Reaches S γ) (limits : ∀ c, r c D.direct → Limit r c) (J : L.Context G)
include h limits

theorem limitHeight (lim : Limit r γ) (cof : UnboundedStrong S γ)
    (dir : StrongAt S γ → r γ D.direct) :
    ∃ d, Height S J γ d ∧ (J.mem (J.check S γ) d ∨ J.check S γ = d) ∧
      Regular J.mem d ∧ BelowDC J.mem d := by
  by_cases k : StrongAt S γ
  · exact ⟨_,.inl ⟨k,rfl⟩,.inr rfl,h.direct limits J lim (dir k)⟩
  obtain ⟨d,succ⟩ := Collapse.successor (J.base S) (J.checkLimit S γ lim) (h.regulars limits J)
  exact ⟨d,.inr ⟨k,succ⟩,.inl succ.above,h.inverse limits J lim cof k succ⟩

end Reaches
end Frame
#print axioms Frame.Reaches.limitHeight
end LTF.CHOICE.Lift.Iteration.Segment
