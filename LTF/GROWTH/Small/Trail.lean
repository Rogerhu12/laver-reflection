import LTF.GROWTH.Small.Tape

/-! Reason about internal paths by induction on their actual length.
Endpoint and intermediate values are elements of the same PA model. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}

namespace Trail
variable {R Q : M → M → Prop} {F : M → M}

theorem one (h : R x y) : Trail R (num 1) x y := by
  rw [numeral 0]
  exact (nil _ _).snoc h

theorem fold (h : Trail R n x y) (d : Definable₂ Q) (start : Q (num 0) x)
    (step : ∀ i, lt i n → ∀ u v, Q i u → R u v → Q (S i) v) : Q n y := by
  obtain ⟨b,z,_,_,e,f,g⟩ := h
  let A := fun i => ∀ u, Digit b z i u → Q i u
  have df : Definable A := by unfold A Digit S; definable
  refine reach df ?_ ?_ (le_refl n) y f
  · intro u du
    rwa [du.unique e]
  intro i r ih v dv
  obtain ⟨a,t,j,k,l⟩ := g _ r
  rw [dv.unique k]
  exact step i r a t (ih _ j) l

theorem trans (h : Trail R n x y) (g : Trail R m y z) (d : Definable₂ R) :
    Trail R (add n m) x z := by
  let A := fun i u => Trail R (add n i) x u
  have df : Definable₂ A := by unfold A Trail Digit S; definable
  refine g.fold df ?_ ?_
  · unfold A
    rwa [add_zero]
  intro i _ u v ih e
  unfold A
  rw [add_succ]
  exact ih.snoc e

theorem trace (d : Definable₂ R) (f : Definable₂ (fun i x => F i = x))
    (e : ∀ i, lt i n → R (F i) (F (S i))) :
    Trail R n (F (num 0)) (F n) := by
  let A := fun i => ∀ x, F i = x → Trail R i (F (num 0)) x
  have ta : Definable₂ (fun i x => Trail R i (F (num 0)) x) := by
    unfold Trail Digit S
    definable
  have df : Definable A :=
    dp_all (dp_imp (app₂ (R := fun i x => F i = x) f (dt_var 1) (dt_var 0))
      (app₂ (R := fun i x => Trail R i (F (num 0)) x) ta (dt_var 1) (dt_var 0)))
  refine reach df ?_ ?_ (le_refl n) _ rfl
  · intro u hu
    change F (num 0) = u at hu
    rw [← hu]
    exact nil ..
  intro i ix ih v hv
  change F (S i) = v at hv
  rw [← hv]
  exact (ih _ rfl).snoc (e _ ix)

theorem split (h : Trail R (add n m) x y) (d : Definable₂ R) :
    ∃ u, Trail R n x u ∧ Trail R m u y := by
  obtain ⟨F,f,a,b,e⟩ := h.stream
  have front := trace (n := n) d f (fun i l => e i (lt_of_lt_of_le l (le_add_right ..)))
  let G := fun i => F (add n i)
  have g : Definable₂ (fun i x => G i = x) :=
    app₂ (R := fun i x => F i = x) f (dt_add (dt_const n) (dt_var 0)) (dt_var 1)
  have tail := trace (n := m) d g (fun i l => by
    unfold G
    rw [add_succ]
    exact e _ (add_lt_add_left l n))
  rw [a] at front
  unfold G at tail
  rw [add_zero,b] at tail
  exact ⟨_,front,tail⟩

theorem total (R : M → M → Prop) (d : Definable₂ R) (g : ∀ x, ∃ y, R x y) (x n : M) :
    ∃ y, Trail R n x y := by
  let A := fun i => ∃ y, Trail R i x y
  have df : Definable A := by unfold A Trail Digit S; definable
  refine induction_on n df ⟨_,nil ..⟩ ?_
  intro i ih
  obtain ⟨y,t⟩ := ih
  obtain ⟨z,l⟩ := g y
  exact ⟨z,t.snoc l⟩

#print axioms fold
#print axioms split
#print axioms total
end Trail
end LTF.GROWTH.Small
