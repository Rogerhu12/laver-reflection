import LTF.HUGE.Seed.Fixed

/-! If a smaller ordinal surjected onto the critical ordinal, its image would attain the critical ordinal at a fixed argument. The original value is also fixed, a contradiction. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

structure First (r : X → X → Prop) (e k : X) : Prop where
  ord : Ordinal r k
  moved : ¬ Reads r e k k
  fixed : ∀ i, r i k → Reads r e i i

namespace First
variable (p₀ : First r e k) (S : Shift r V W e)
include p₀ S

theorem grows (h : Reads r e k y) : r k y := by
  have sub : G.Sub r k y := fun i m => (S.edge (p₀.fixed i m) h).mp m
  rcases (S.src.sets.base k).ordLe p₀.ord ((S.ordinal h).mp p₀.ord) sub with eq|m
  · subst y
    exact (p₀.moved h).elim
  exact m

theorem above (m : r w V) (num : ∀ i, r i w ↔ InOmega r i) : r w k := by
  have B := S.src.sets.base w
  rcases B.compareOrd (S.src.sets.omegaLimit num).1 p₀.ord with eq|lt|gt
  · subst w
    exact (p₀.moved (S.fixedOmega m num)).elim
  · exact lt
  exact (p₀.moved (S.fixedNat ((num k).mp gt))).elim

theorem noBijection (mk : r k V) (l : r b k) (h : Bijection r f b k) : False := by
  have mb := S.src.down mk l
  obtain ⟨y,hy⟩ := S.total mk
  obtain ⟨g,hg⟩ := S.total (S.src.graph mb mk h.1.1)
  have d := (S.bijection hg (p₀.fixed _ l) hy).mp h
  obtain ⟨i,m,u⟩ := d.1.2 k (p₀.grows S hy)
  obtain ⟨a,t,_⟩ := h.1.1.2.1 i m
  have ma := h.1.1.2.2 i a t
  have v := (S.reads hg (p₀.fixed i (p₀.ord.1 b l i m)) (p₀.fixed a ma)).mp t
  have eq := Collapse.single d.1.1 v u
  exact (S.src.sets.base k).ir k (eq ▸ ma)

theorem card (mk : r k V) (m : r w V) (num : ∀ i, r i w ↔ InOmega r i) :
    CardinalAbove r w k :=
  ⟨p₀.ord,p₀.above S m num,fun _ l ⟨_,h⟩ => p₀.noBijection S mk l h⟩

#print axioms card
end First

end LTF.HUGE.Standard.Seed
