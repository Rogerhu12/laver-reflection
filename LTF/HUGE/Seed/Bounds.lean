import LTF.HUGE.Seed.Map

/-! Closure of a limit stage under subsets, full power sets and arbitrary graphs with bounded coordinates. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

def Power (r : X → X → Prop) (a b : X) := ∀ t, r t b ↔ G.Sub r t a

namespace Boundary
variable (D : Boundary r V)
include D

theorem subset (h : r a V) (s : G.Sub r b a) : r b V := by
  obtain ⟨t,_,c,m,_,l⟩ := D.bound.common a a h h
  exact l b fun x k => c a m x (s x k)

theorem next (h : r a V) (n : Next r a b) : r b V := by
  obtain ⟨t,_,c,m,_,l⟩ := D.bound.common a a h h
  apply l b
  intro x k
  rcases (n x).mp k with f|rfl
  · exact c a m x f
  exact m

theorem power (h : r a V) (p : Power r a b) : r b V := by
  obtain ⟨l,m,st⟩ := D.level
  let R := D.sets.base V
  rw [R.stageEq m.1 st] at h ⊢
  obtain ⟨i,t,u⟩ := (R.finalStage m _).mp h
  obtain ⟨j,d,g⟩ := m.2.2 i t
  refine (R.stageFormula l b).mpr ⟨j,d,?_⟩
  intro x k
  exact (R.stageFormula j x).mpr ⟨i,g,fun y n =>
    R.stageClosed (m.1.down t) a u y ((p x).mp k y n)⟩

theorem powerOf (h : r a V) : ∃ b, r b V ∧ Power r a b := by
  obtain ⟨b,p⟩ := (D.sets.ground V).power a
  exact ⟨b,D.power h p,p⟩

theorem relation (ha : r a V) (hb : r b V)
    (g : ∀ p, r p f → ∃ x y, r x a ∧ r y b ∧ OP r x y p) : r f V := by
  obtain ⟨t,mt,c,ma,mb,_⟩ := D.bound.common a b ha hb
  obtain ⟨d,md,pd⟩ := D.powerOf mt
  obtain ⟨u,mu,pu⟩ := D.powerOf md
  apply D.subset mu
  intro p hp
  obtain ⟨x,y,m,k,i,j,l,n,o⟩ := g p hp
  have hx := c a ma x m
  have hy := c b mb y k
  apply (pu p).mpr
  intro v e
  rcases (o v).mp e with rfl|rfl
  · apply (pd _).mpr
    intro z hz
    rcases (l z).mp hz with rfl|rfl <;> exact hx
  apply (pd _).mpr
  intro z hz
  rcases (n z).mp hz with rfl|rfl
  · exact hx
  exact hy

theorem graph (ha : r a V) (hb : r b V) (g : MapsTo r f a b) : r f V := by
  apply D.relation ha hb
  intro p m
  obtain ⟨x,y,k,o⟩ := g.1 _ m
  exact ⟨x,y,k,g.2.2 _ _ ⟨p,m,o⟩,o⟩

#print axioms power
#print axioms graph
end Boundary

end LTF.HUGE.Standard.Seed
