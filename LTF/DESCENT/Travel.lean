import LTF.DESCENT.TopAction

/-! A witness with old parameters is still a witness at full height.
Induction takes place inside PA at the actual top index. Only the
two one-place tests below are moved at a successor. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.TOP3.Offset
open LTF.G.TwoLevels (Aux holds put)
variable {M : Type} [Ops M] [IsPA M] {A : Family M} {t : M}

def seek : Aux 1 := .ex 0 (.both (.low 0 0) (.pred 0))

structure Travel (A : Family M) (t : M) (Q : M → M → Prop) : Prop where
  defined : Definable₂ Q
  step : ∀ i, lt i t → ∃ q,
    (∀ x, A.cut i x → (Q i x ↔ A.test q x)) ∧
    (∀ x, A.cut (S i) x → (Q (S i) x ↔ A.test (A.j q) x)) ∧
    A.Moves i seek q (fun _ => num 0) ∧
    ∀ x, A.cut (num 0) x → A.Moves i (.pred (0 : Fin 1)) q (fun _ => x)

namespace Travel
variable {Q : M → M → Prop} (r : Travel A t Q)

def returns (A : Family M) (Q : M → M → Prop) (i : M) :=
  (∃ x, A.cut i x ∧ Q i x) → ∃ x, A.cut (num 0) x ∧ A.cut i x ∧ Q i x

include r

omit [IsPA M] in
theorem definedReturns : Definable (returns A Q) := by
  have dc := A.dc
  have dq := r.defined
  unfold returns
  definable

theorem reflect (rise : A.Rises t) : returns A Q t := by
  refine Family.through t r.definedReturns ?_ ?_
  · rintro ⟨x,h,k⟩
    exact ⟨x,h,h,k⟩
  rintro i hi ih ⟨y,hy,ky⟩
  obtain ⟨q,lo,up,ex,atom⟩ := r.step i hi
  simp [Family.Moves,seek,holds,put,Family.window] at ex
  obtain ⟨u,hu,ku⟩ := ex.mpr ⟨y,hy,(up y hy).mp ky⟩
  obtain ⟨x,old,hx,kx⟩ := ih ⟨u,hu,(lo u hu).mpr ku⟩
  have next := A.riseAt rise (le_of_lt hi) x hx
  have f := atom x old
  change A.test q x ↔ A.test (A.j q) (A.h x) at f
  rw [A.fixed x old] at f
  exact ⟨x,old,next,(up x next).mpr (f.mp ((lo x hx).mp kx))⟩

end Travel
end LTF.DESCENT
