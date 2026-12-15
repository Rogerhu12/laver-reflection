import LTF.CHOICE.CollapseTranslate

/-! Bounded collections of names on the smaller side supply exactly
the two range requirements of the local choice jump. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}

def Covers (s : Y → Y → Prop) (t : Z → Z → Prop) (read : Z → Y) :=
  ∀ A, ∃ V, ∀ x, s x A → ∃ z, t z V ∧ read z = x

theorem nameCover {R : LTF.CHOICE.Poset t} {J : R.Cond → Prop} (D : R.Context J) :
    Covers D.mem t D.eval := by
  intro A
  obtain ⟨a,rfl⟩ := D.rep A
  obtain ⟨V,ma,cl⟩ := D.rows.cover a
  refine ⟨V,?_⟩
  intro x mx
  obtain ⟨z,_,_,e,h⟩ := (D.entries x a).mp mx
  exact ⟨z,closedSubname cl ma e,h⟩

variable {P Q : LTF.CHOICE.Poset r} {H : P.Cond → Prop} {G : Q.Cond → Prop}
  (C : Q.Context G) (E : P.Context H) (B : Base r)
  {k m : Z → X} {read : Z → Y} {inc : Y → C.Universe} {move : Y → E.Universe}
  {i : C.Universe → E.Universe} {d v L : X}

theorem rangeNames (S : Base t) (I : Initial t r k) (J : Initial s C.mem inc)
    (N : Initial C.mem E.mem i) (old : ∃ A, k A = Q.base)
    (cover : Covers s t read) (small : ColumnBounds t r k d v L)
    (graph : Restricted t r k m)
    (left : ∀ z, C.eval (k z) = inc (read z)) (right : ∀ z, E.eval (m z) = move (read z))
    (clean : ∀ x, i (C.eval x) = E.eval (Trim.clean B Q.base x)) (A : Y) :
    E.RangeNames s (fun y => i (inc y)) move d v L A := by
  obtain ⟨a,eq⟩ := old
  obtain ⟨V,h⟩ := cover A
  obtain ⟨U,j,f,mj,allowed,bound,e⟩ := translated S B I small graph a V
  rw [eq] at bound e
  have val (z) : E.eval (Trim.clean B Q.base (k z)) = i (inc (read z)) :=
    (clean _).symm.trans (congrArg i (left z))
  refine ⟨U,j,f,mj,allowed,?_,?_⟩
  · intro x mx
    obtain ⟨z,mz,rfl⟩ := h x mx
    exact ⟨_,_,bound z mz,(e _ _).mpr ⟨z,mz,rfl,rfl⟩,val z⟩
  intro u w p x _ hit
  obtain ⟨z,_,rfl,rfl⟩ := (e _ _).mp p
  have same := J.inject _ _ (N.inject _ _ ((val z).symm.trans hit))
  exact (right z).trans (congrArg move same)

#print axioms rangeNames
end LTF.CHOICE.Collapse
