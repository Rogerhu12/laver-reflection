import LTF.CHOICE.Scope
import LTF.CHOICE.LiftSampleGraph
import LTF.CHOICE.LiftAdmit

/-! Two applications of ground regularity suffice for a direct
limit. First bound supports over the positions for a fixed stem,
then bound the resulting sections over all stems. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {μ : X}
variable {Q : Poset r} {J : Q.Cond → Prop} {N : Network P} {i : X}
  {ρ : Projection P.order Q.order} {W : Samples π μ}

namespace Samples

theorem bounds (S : Base r) {tail b : X} (ord : Ordinal r b)
    (rp : RegularOn r P.base b) (ri : RegularOn r μ b) (live : ∃ x, r x b)
    (small : ∀ x : L.Cond, Ladder.Bounded r tail x.val b)
    {domain image : X} (g : W.Codes image) (supp : Support P image tail domain) :
    ∃ v, r v b ∧ ∀ j, r j b → r j domain → r j v := by
  apply supp.bound S.toSets ord rp
  intro p hp
  let U := fun i j => r j b ∧ r j tail ∧ ∃ x n, W.mark i p x ∧ Reads r x j n
  have d : Formula r U := by
    intro Γ instScope i j hi hj
    unfold U
    apply TypedPure.both (.mem hj (.param b))
    apply TypedPure.both (.mem hj (.param tail))
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (W.formula (.wk (.wk hi)) (.param p) (.wk .top))
      (TypedPure.reads (.wk .top) (.wk (.wk hj)) .top)
  have each (i : X) (_ : r i μ) : ∃ v, r v b ∧ Bounds r U i v := by
    by_cases hit : ∃ x, W.mark i p x
    · obtain ⟨x,m⟩ := hit
      obtain ⟨v,l,k⟩ := small ⟨x,m.2.1⟩
      refine ⟨v,l,?_⟩
      rintro j ⟨mj,u,y,n,h,e⟩
      rw [unique (s := ⟨p,hp⟩) h m] at e
      exact k j mj u n e
    obtain ⟨v,l⟩ := live
    refine ⟨v,l,?_⟩
    rintro j ⟨_,_,x,_,e,_⟩
    exact (hit ⟨x,e⟩).elim
  obtain ⟨v,l,k⟩ := ri.sections S.toSets ord d each
  refine ⟨v,l,?_⟩
  rintro j mj u ⟨x,n,e,w⟩
  obtain ⟨i,m⟩ := (g ⟨p,hp⟩ x).mp e
  exact k i m.1 j ⟨mj,u,x,n,m,w⟩

end Samples
#print axioms Samples.bounds
end LTF.CHOICE.Lift
