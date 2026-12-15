import LTF.CHOICE.LiftCheckpoint

/-! At a limit, short DC follows from the successor cuts. At a
direct limit, small forcing below one suitable cut suffices for
each given domain. At an inverse limit the old cofinal map is
still cofinal. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
namespace Frame
open Collapse
variable {F : B.Frame N s} {d γ : X} {G : L.Cond → Prop}

def Reaches (F : B.Frame N s) (S : Base r) (γ : X) :=
  ∀ μ, r μ γ → ∃ a : Sites r D.tail, ∃ d,
    r a.val γ ∧ r μ d ∧ r d γ ∧ F.Checkpoint S a d

namespace Reaches
variable (h : F.Reaches S γ) (limits : ∀ c, r c D.direct → Limit r c) (J : L.Context G)
include h limits

theorem below : BelowDC J.mem (J.check S γ) := by
  intro i mi
  obtain ⟨μ,l,rfl⟩ := (J.checkTrace S γ i).mp mi
  obtain ⟨_,_,_,k,_,e⟩ := h μ l
  exact (e.terminal limits J).2 _ (((J.initial S).edge _ _).mp k)

theorem regulars : ∀ i, J.mem i (J.check S γ) →
    ∃ z, (J.mem z (J.check S γ) ∨ z = J.check S γ) ∧ J.mem i z ∧ Regular J.mem z := by
  intro i mi
  obtain ⟨μ,l,rfl⟩ := (J.checkTrace S γ i).mp mi
  obtain ⟨_,d,_,k,m,e⟩ := h μ l
  exact ⟨J.check S d,.inl (((J.initial S).edge _ _).mp m),((J.initial S).edge _ _).mp k,
    (e.terminal limits J).1⟩

theorem direct (lim : Limit r γ) (dir : r γ D.direct) :
    Regular J.mem (J.check S γ) ∧ BelowDC J.mem (J.check S γ) := by
  refine ⟨⟨J.checkLimit S γ lim,?_⟩,h.below limits J⟩
  intro i mi
  obtain ⟨μ,l,rfl⟩ := (J.checkTrace S γ i).mp mi
  obtain ⟨_,_,low,k,_,e⟩ := h μ l
  exact e.direct limits J lim dir low k

theorem inverse (lim : Limit r γ) (cof : UnboundedStrong S γ) (inv : ¬ StrongAt S γ)
    {v : J.Universe} (succ : Successor J.mem (J.check S γ) v) :
    Regular J.mem v ∧ BelowDC J.mem v := by
  obtain ⟨a,f,ma,m,n⟩ := singularLimit S lim cof inv
  have c : Cofinal J.mem (J.check S f) (J.check S a) (J.check S γ) := by
    refine ⟨oldMap (J.initial S) m,?_⟩
    intro x mx
    obtain ⟨i,mi,rfl⟩ := (J.checkTrace S γ x).mp mx
    obtain ⟨j,y,e,l⟩ := n i mi
    exact ⟨_,_,(J.initial S).read_up e,((J.initial S).edge _ _).mp l⟩
  exact inverseLimit (J.base S).toSets succ (h.below limits J) (((J.initial S).edge _ _).mp ma) c

end Reaches
end Frame
#print axioms Frame.Reaches.direct
#print axioms Frame.Reaches.inverse
end LTF.CHOICE.Lift.Iteration.Segment
