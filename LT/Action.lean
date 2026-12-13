import LT.Algebra

/-! Truncated valuations, the action of a row, and its critical point. -/

namespace Laver

theorem rowPeriod_lt {s a : Nat} (h : a % 2^s ≠ 0) : rowPeriod s a < 2^s := by
  have ha := Nat.mod_lt a (Nat.two_pow_pos s)
  have hp := period_spec s a
  by_cases hn : rowPeriod s a < 2^s
  · exact hn
  have hone := hp.before 1 (by decide) (by omega)
  have h₂ := (op_rise ha 1).resolve_left hone
  have hb := rise_block (i := 1) ha (2^s - 2) (by
    intro i _ hi
    exact hp.before _ (by omega) (by omega))
  have hlt := op_lt (Nat.two_pow_pos s) (a % 2^s) (1 + (2^s - 2))
  omega

def v : Nat → Nat → Nat
  | 0, _ => 0
  | s+1, x => if 2^(s+1) ∣ x then s+1 else v s x

theorem v_le (s x : Nat) : v s x ≤ s := by
  induction s with
  | zero => exact Nat.le_refl _
  | succ s ih => rw [v]; split <;> omega

theorem le_v {r s : Nat} (h : r ≤ s) (x : Nat) : r ≤ v s x ↔ 2^r ∣ x := by
  induction s with
  | zero =>
    have : r = 0 := by omega
    simp [this]
  | succ s ih =>
    rw [v]
    split
    · rename_i hx
      exact iff_of_true h (Nat.dvd_trans (Nat.pow_dvd_pow _ h) hx)
    · rename_i hx
      by_cases h' : r ≤ s
      · exact ih h'
      have he : r = s+1 := by omega
      rw [he]
      exact iff_of_false (by have := v_le s x; omega) hx

theorem v_top (s x : Nat) : v s x = s ↔ x % 2^s = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← le_v (Nat.le_refl s)]
  have := v_le s x
  omega

theorem v_ne {s x : Nat} (h : x < 2^s) : v s x < s ↔ x ≠ 0 := by
  have hs := v_le s x
  have ht := v_top s x
  rw [Nat.mod_eq_of_lt h] at ht
  omega

theorem v_pow {r s : Nat} (h : r ≤ s) : v s (2^r) = r := by
  have hs := v_le s (2^r)
  have h₁ := (le_v h (2^r)).mpr (Nat.dvd_refl _)
  have h₂ := (le_v hs (2^r)).mp (Nat.le_refl _)
  exact Nat.le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by decide)).mp h₂) h₁

theorem v_mod (s x : Nat) : v s (x % 2^s) = v s x := by
  have eq (r : Nat) (h : r ≤ s) : r ≤ v s (x % 2^s) ↔ r ≤ v s x := by
    rw [le_v h, le_v h, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow _ h)]
  exact Nat.le_antisymm ((eq _ (v_le _ _)).mp (Nat.le_refl _))
    ((eq _ (v_le _ _)).mpr (Nat.le_refl _))

def act (s a t : Nat) : Nat := v s (table s a (2^t))
def Fix (s a u : Nat) : Prop := ∀ i, i < u → act s a i = i

theorem v_table {r s : Nat} (h : r ≤ s) (a x : Nat) :
    r ≤ v s (table s a x) ↔ rowPeriod r a ∣ x := by
  rw [le_v h, Nat.dvd_iff_mod_eq_zero, project h, zero_iff]

theorem act_spec (s a x : Nat) : v s (table s a x) = act s a (v s x) := by
  have eq (r : Nat) (h : r ≤ s) :
      r ≤ v s (table s a x) ↔ r ≤ v s (table s a (2^v s x)) := by
    obtain ⟨p, hp, he⟩ := rowPeriod_power r a
    rw [v_table h, v_table h, he, Nat.pow_dvd_pow_iff_le_right (by decide),
        le_v (Nat.le_trans hp h)]
  exact Nat.le_antisymm ((eq _ (v_le _ _)).mp (Nat.le_refl _))
    ((eq _ (v_le _ _)).mpr (Nat.le_refl _))

theorem act_le (s a t : Nat) : act s a t ≤ s := v_le _ _

theorem act_ge {s t : Nat} (h : t ≤ s) (a : Nat) : t ≤ act s a t :=
  (v_table h _ _).mpr (rowPeriod_dvd _ _)

theorem act_top (s a : Nat) : act s a s = s :=
  Nat.le_antisymm (act_le _ _ _) (act_ge (Nat.le_refl s) _)

theorem act_strict {s a u w : Nat} (hu : act s a u < s) (h : u < w) :
    act s a u < act s a w := by
  let r := act s a u
  have h₁ : rowPeriod r a ∣ 2^u :=
    (v_table (Nat.le_of_lt hu) _ _).mp (Nat.le_refl _)
  have h₂ : rowPeriod (r+1) a ∣ 2^(u+1) := by
    rw [Nat.pow_succ]
    rcases rowPeriod_double r a with he | he
    · rw [he]; exact Nat.dvd_trans h₁ (Nat.dvd_mul_right _ _)
    · rw [he]; exact Nat.mul_dvd_mul_right h₁ 2
  exact (v_table (show r+1 ≤ s from hu) _ _).mpr
    (Nat.dvd_trans h₂ (Nat.pow_dvd_pow 2 h))

theorem act_fix_below (s a : Nat) : Fix s a (v s a) := by
  intro i hi
  have h := v_le s a
  have h₁ := act_ge (show i ≤ s by omega) a
  by_cases h₂ : i < act s a i
  · have hr : i+1 ≤ s := by omega
    have hx := (v_table hr a (2^i)).mp h₂
    have ha := Nat.mod_eq_zero_of_dvd ((le_v hr a).mp hi)
    have hzero := (zero_iff (i+1) a (2^i)).mpr hx
    rw [← table_mod_left, ha, table_zero, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self i))] at hzero
    have := Nat.two_pow_pos i
    omega
  omega

theorem act_moves {s a : Nat} (h : v s a < s) : v s a < act s a (v s a) := by
  let r := v s a
  have hr : r+1 ≤ s := h
  have hne : a % 2^(r+1) ≠ 0 := by
    intro he
    have : r+1 ≤ r := (le_v hr a).mpr (Nat.dvd_of_mod_eq_zero he)
    omega
  have hp := rowPeriod_lt hne
  obtain ⟨j, _, hj⟩ := rowPeriod_power (r+1) a
  rw [hj, Nat.pow_lt_pow_iff_right (by decide)] at hp
  apply (v_table hr _ _).mpr
  rw [hj]; exact Nat.pow_dvd_pow _ (by omega)

theorem fix_iff {s u : Nat} (h : u ≤ s) (a : Nat) : Fix s a u ↔ u ≤ v s a := by
  constructor
  · intro hf
    by_cases h' : v s a < u
    · have eq := hf _ h'
      have lt := act_moves (Nat.lt_of_lt_of_le h' h)
      omega
    omega
  · intro hu i hi
    exact act_fix_below s a i (Nat.lt_of_lt_of_le hi hu)

theorem act_mono {s a u w : Nat} (h : u ≤ w) : act s a u ≤ act s a w := by
  apply (v_table (act_le s a u) _ _).mpr
  have h₁ := (v_table (act_le s a u) a (2^u)).mp (Nat.le_refl _)
  exact Nat.dvd_trans h₁ (Nat.pow_dvd_pow 2 h)

theorem act_zero {s t : Nat} (h : t ≤ s) : act s 0 t = t := by
  rw [act, table_zero, v_mod, v_pow h]

theorem act_comp (s a b t : Nat) :
    act s (comp s a b) t = act s a (act s b t) := by
  rw [act, comp_table, act_spec]
  rfl

theorem act_intertwine (s a b t : Nat) :
    act s (table s a b) (act s a t) = act s a (act s b t) := by
  rw [← act_comp, comp_intertwine, act_comp]

theorem fix_lift {s b u : Nat} (h : u ≤ s) (hf : Fix s b u) (a : Nat) :
    Fix s (table s a b) (act s a u) := by
  rw [fix_iff (act_le _ _ _), act_spec]
  exact act_mono ((fix_iff h b).mp hf)

theorem fixed_initial {s a t : Nat} (ht : t < s) (he : act s a t = t) : Fix s a (t+1) := by
  intro i hi
  induction t generalizing i with
  | zero =>
    have : i = 0 := by omega
    exact this.symm ▸ he
  | succ t ih =>
    by_cases h : i = t+1
    · exact h.symm ▸ he
    have h₁ := act_mono (a := a) (s:=s) (show t ≤ t+1 by omega)
    have h₂ := act_strict (show act s a t < s by omega) (show t < t+1 by omega)
    have h₃ := act_ge (s:=s) (t:=t) (by omega) a
    exact ih (by omega) (by omega) _ (by omega)

end Laver
