import LTF.CHOICE.LiftGeneric

/-! Augmenting a definable dense family by all principal downsets.
The constructed filter still meets the original requirements. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}

open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {D : M → X → Prop}

namespace Enriched
variable (S : Schedule A D)

def rows (i : M) (p : X) :=
  (∃ j, i = pair (num 0) j ∧ D j p) ∨
  ∃ j, i = pair (num 1) j ∧ A.le p (S.read j)

theorem rowDef : Definable₂ (fun i j => rows S i (S.read j)) := by
  unfold Definable₂ rows
  repeat' first
    | apply app₂ S.rowDef
    | apply app₂ S.orderDef
    | apply dp_or
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

def schedule : Schedule A (rows S) :=
  ⟨S.read,S.onto,S.orderDef,rowDef S⟩

theorem original (i : M) (p : X) : rows S (pair (num 0) i) p ↔ D i p := by
  constructor
  · rintro (⟨j,e,h⟩|⟨j,e,_⟩)
    · rw [(pair_inj e).2]
      exact h
    exact ((by decide : (0 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1)).elim
  exact fun h => .inl ⟨i,rfl,h⟩

theorem principal : Principal A (rows S) := by
  intro q
  obtain ⟨i,rfl⟩ := S.onto q
  refine ⟨pair (num 1) i,?_⟩
  intro p
  constructor
  · rintro (⟨j,e,_⟩|⟨j,e,h⟩)
    · exact ((by decide : (0 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1.symm)).elim
    rw [(pair_inj e).2]
    exact h
  exact fun h => .inr ⟨i,rfl,h⟩

theorem through (p : X) : ∃ H, Generic A D H ∧ H p ∧ Saturated A H ∧
    Definable (fun i => H (S.read i)) := by
  obtain ⟨H,g,h,f⟩ := (schedule S).through p
  refine ⟨H,⟨g.toFilter,?_⟩,h,ofGeneric g (principal S),f⟩
  intro i q a b
  have t : A.DenseBelow q (rows S (pair (num 0) i)) := by
    intro x l
    obtain ⟨y,m,r⟩ := b x l
    exact ⟨y,m,(original S i y).mpr r⟩
  obtain ⟨x,u,v⟩ := g.meetBelow _ _ a t
  exact ⟨x,u,(original S i x).mp v⟩

end Enriched

theorem alignedGeneric {π : Projection A B} {f : X → Y} {q : Y}
    {R : M → Y → Prop} (s : Schedule B R) (a : Aligned π f q) :
    ∃ G, Generic B R G ∧ G q ∧ Definable (fun i => G (s.read i)) ∧
      ∀ x, π.project G x → G (f x) := by
  obtain ⟨G,g,m,t,d⟩ := Enriched.through s q
  exact ⟨G,g,m,d,fun _ h => a.includes t m h⟩

#print axioms alignedGeneric
end LTF.CHOICE.Lift
