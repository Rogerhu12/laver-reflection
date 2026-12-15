import LTF.CHOICE.CollapseSupremumBound
import LTF.CHOICE.LiftOrderDirect

/-! The direct-limit test may be performed on the supremum or
on the restriction of the history below its indexing ordinal. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {S t μ i j γ ν γ' ν' : X} {a b c d : Nat}

theorem Supremum.localEq {T : X} (s : Supremum r S t μ)
    (k : Recursion.SameAt r t S T) : Supremum r T t μ := by
  intro x
  apply (s x).trans
  constructor
  · rintro ⟨j,a,v,m,⟨d,l,o,p,b,g,e⟩,h⟩
    exact ⟨j,a,v,m,⟨d,l,o,p,b,g,e.changeAt k m⟩,h⟩
  rintro ⟨j,a,v,m,⟨d,l,o,p,b,g,e⟩,h⟩
  exact ⟨j,a,v,m,⟨d,l,o,p,b,g,e.changeAt (fun _ q z => (k _ q z).symm) m⟩,h⟩

namespace Supremum
variable (s : Supremum r S t μ) (h : Growth r S t)
include s h

theorem directEq (B : Base r) (u : Direct r S t) : t = μ := by
  have lim := u.1.1
  apply B.ext
  intro x
  refine ⟨s.covers h B lim.1 x,?_⟩
  intro m
  obtain ⟨i,a,v,mi,e,l⟩ := (s x).mp m
  obtain ⟨j,mj,k⟩ := lim.2.2 i mi
  obtain ⟨w,d,z,y,p,q,b,g,entry,low⟩ := u.2 j mj
  have nextRow : Coordinate r S j w z := ⟨d,y,p,q,b,g,entry⟩
  exact lim.1.1 w low x (h.later _ _ _ _ _ _ k mj e nextRow x l)

theorem direct (B : Base r) (lim : Limit r t) : Direct r S t ↔ RankRegular r μ := by
  constructor
  · intro u
    rw [← s.directEq h B u]
    exact u.1
  intro u
  have e := s.fixed h B lim u
  refine ⟨e.symm ▸ u,?_⟩
  intro i mi
  obtain ⟨a,v,k⟩ := h.total i mi
  have ma := (s a).mpr ⟨i,a,v,mi,k,(h.law _ _ _ mi k).1⟩
  obtain ⟨d,l,o,p,b,g,q⟩ := k
  exact ⟨a,d,v,l,o,p,b,g,q,e.symm ▸ ma⟩

end Supremum
#print axioms Supremum.direct
end LTF.CHOICE.Syntax
