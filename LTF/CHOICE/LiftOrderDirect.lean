import LTF.CHOICE.Fields

/-! The cut at t is decided from rows strictly before t. -/
namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {S S' t i γ d ν k l pool b g : X}

def Direct (r : X → X → Prop) (S t : X) :=
  RankRegular r t ∧ ∀ j, r j t →
    ∃ γ d ν k l pool b g, Fields r S j γ d ν k l pool b g ∧ r γ t

theorem Coded.direct {i j : Nat} : Coded (fun r a => Direct r (a i) (a j)) := by
  unfold Direct
  apply Coded.both Coded.rankRegular
  apply Coded.all
  apply Coded.imp Coded.mem
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.fields Coded.mem

theorem Fields.changeAt (h : Fields r S i γ d ν k l pool b g)
    (u : Recursion.SameAt r t S S') (m : r i t) :
    Fields r S' i γ d ν k l pool b g := by
  obtain ⟨z,v,w⟩ := h
  exact ⟨z,(u i m z).mp v,w⟩

theorem Direct.localEq (h : Direct r S t) (u : Recursion.SameAt r t S S') :
    Direct r S' t := by
  refine ⟨h.1,?_⟩
  intro j m
  obtain ⟨γ,d,ν,k,l,pool,b,g,v,w⟩ := h.2 j m
  exact ⟨γ,d,ν,k,l,pool,b,g,v.changeAt u m,w⟩

#print axioms Direct.localEq
end LTF.CHOICE.Syntax
