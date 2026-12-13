import LTF.LT3.Signs

/-! Eliminate the two smaller alternatives without unfolding their
world relations or the contents of the sign diagrams. -/
namespace LTF.LT3
open Laver.Arith LTF.A.Model
open LaverReflection (slot)

set_option maxRecDepth 4096
variable {M : Type} [Ops M]

private theorem leftAt {n : Nat} (σ : Fin n → M)
    (p q l s t u : Form n) (hl : ¬ sat σ l) (ht : ¬ sat σ t)
    (h : sat σ (.imp (.neg (.and p q)) (.imp (.neg (.and l s)) (.and t u)))) :
    sat σ q := by
  apply Classical.byContradiction
  intro no
  have a : ¬ sat σ (.and p q) := fun g => no ((sat_and ..).mp g).2
  have b : ¬ sat σ (.and l s) := fun g => hl ((sat_and ..).mp g).1
  exact ht ((sat_and ..).mp (h a b)).1

theorem highReading [IsPA M] (σ : Fin 10 → M)
    (gap : lt (add (σ 2) (num 2)) (σ 1))
    (h : sat σ (Endpoint.Signs.higher (slot 8) (slot 9) 10)) :
    sat σ (Endpoint.Signs.holds Mask.world (slot 9) 10) := by
  have ne : σ 1 ≠ add (σ 2) (num 2) := by
    intro e
    rw [e] at gap
    exact lt_irrefl _ gap
  simp only [Endpoint.Signs.higher,LaverReflection.eitherF,LaverReflection.arr,
    LaverReflection.no,LaverReflection.both] at h
  refine leftAt σ _ _ _ _ _ _ ?_ ?_ h
  · exact ne
  · exact lt_asymm gap

end LTF.LT3
