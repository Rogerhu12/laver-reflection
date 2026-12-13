import LTF.A.SubInterpret

/-!
# Access to slots in internal assignments

All positions, suffixes, and assignment codes may be nonstandard.  Induction
on the drop index proves that every earlier slot is readable and that removing
a known first cell cancels one drop.  This identifies the outer length test
with the internal suffix relation at the empty list.
-/
namespace LTF.A.Model
open Laver.Arith (Term)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {a l i b x : M}

/-- Every index strictly below an accepted drop has a value. -/
theorem get_of_drop (h : Drops a l b) (hi : lt i l) : ∃ z, Gets a i z := by
  have d := drops_def a
  have g := gets_def a
  let P := fun j => ∀ t k, Drops a j t → lt k j → ∃ z, Gets a k z
  have dp : Definable P := by unfold P; definable
  suffices f : P l from f b i h hi
  apply induction_on l dp
  · intro _ k _ hk
    exact False.elim (not_lt_zero k hk)
  · intro j ih t k ht hk
    obtain ⟨z,_,_,hb,_,hd⟩ := drops_pair.mp ht
    rcases lt_succ.mp hk with r|rfl
    · exact ih _ _ hd r
    · exact ⟨z,t,hb,hd⟩

theorem sat_endDrop (e : Fin n → M) (a k : Term n) :
    sat e (Outer.endDrop a k) ↔ Drops (val e a) (val e k) (num 0) := by
  rw [Outer.endDrop, Outer.Length.lastDrop, sat_sub, ← Bd.out_toFm, ← bv, bv_drop]
  rfl

private theorem read_len (e : Fin n → M) (a k : Term n) :
    sat e (Outer.len a k) ↔
      (¬(val e a = num 0 ∧ val e k = num 0) → ∃ x y j,
        val e a = pair x y ∧ val e k = S j ∧ Drops y j (num 0)) := by
  simp only [Outer.len, sat, sat_and, sat_ex, sat_endDrop, val_lift]
  rfl

theorem drop_of_sat_len (e : Fin n → M) (a k : Term n) (h : sat e (Outer.len a k)) :
    Drops (val e a) (val e k) (num 0) := by
  by_cases h0 : val e a = num 0 ∧ val e k = num 0
  · rw [h0.1,h0.2]
    exact drops_start _
  · obtain ⟨x,y,j,hx,hj,hd⟩ := (read_len e a k).mp h h0
    rw [hx,hj]
    exact drops_next x hd

/-- Each drop consumes at least one unit of the input code. -/
theorem drops_budget (h : Drops a i b) : le (add i b) a := by
  have d := drops_def a
  let P := fun j => ∀ t, Drops a j t → le (add j t) a
  have dp : Definable P := by unfold P le; definable
  suffices f : P i from f b h
  apply induction_on i dp
  · intro t ht
    rw [zero_add,drops_zero.mp ht]
    exact le_refl _
  · intro j ih t ht
    obtain ⟨z,_,_,_,_,hd⟩ := drops_pair.mp ht
    rw [succ_add, ← add_succ]
    exact le_trans (add_le_add_left (succ_le_of_lt (snd_lt_pair z t)) j) (ih _ hd)

/-- Cancellation needs a strict index bound on the shorter input.
The budget for its nonempty suffix supplies this bound. -/
theorem drops_cons_iff : Drops (pair x a) (S i) b ↔ Drops a i b := by
  refine ⟨?_,drops_next x⟩
  have d := drops_def a
  have d' := drops_def (pair x a)
  let P := fun j => ∀ t, Drops (pair x a) (S j) t → Drops a j t
  have dp : Definable P := by unfold P S; definable
  suffices f : P i from f b
  apply induction_on i dp
  · intro t ht
    obtain ⟨z,_,_,_,_,hd⟩ := drops_pair.mp ht
    exact drops_zero.mpr (pair_inj (drops_zero.mp hd)).2
  · intro j ih t ht
    obtain ⟨z,_,_,_,_,hd⟩ := drops_pair.mp ht
    have h' := ih _ hd
    have hza : le (pair z t) a := lt_succ.mp h'.2.1
    have hj := lt_of_lt_of_le (lt_add_of_pos_right j (pair_pos z t)) (drops_budget h')
    exact drops_step hj (lt_of_lt_of_le (fst_lt_pair z t) hza)
      (lt_of_lt_of_le (snd_lt_pair z t) hza) hza h'

theorem sat_len_iff (e : Fin n → M) (a k : Term n) :
    sat e (Outer.len a k) ↔ Drops (val e a) (val e k) (num 0) := by
  refine ⟨drop_of_sat_len e a k,fun h => (read_len e a k).mpr ?_⟩
  intro hn
  rcases zero_or_succ (val e k) with hk|⟨j,hk⟩
  · rw [hk] at h
    exact False.elim (hn ⟨(drops_zero.mp h).symm,hk⟩)
  · rw [hk] at h
    obtain ⟨z,t,_,hz⟩ := get_of_drop h (zero_lt_succ j)
    have e0 := drops_zero.mp hz
    rw [← e0] at h
    exact ⟨z,t,j,e0.symm,hk,drops_cons_iff.mp h⟩

end LTF.A.Model
