import LT.Columns

/-! The rows R_i, their powers, and the partial products L_r of §4. -/

namespace Laver.Columns

variable {s a H : Nat}

theorem gamma_le (s a i : Nat) : gamma s a i ≤ s := by
  rw [gamma_R]; exact v_le _ _

theorem gamma_mono {i j : Nat} (h : i ≤ j) : gamma s a i ≤ gamma s a j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (act_ge (gamma_le s a j) a)

theorem gamma_next {i : Nat} (hi : gamma s a i < s) :
    gamma s a i < gamma s a (i+1) := by
  induction i with
  | zero => exact act_moves hi
  | succ i ih =>
    have h := Nat.lt_of_le_of_lt (gamma_mono (Nat.le_succ i)) hi
    exact act_strict hi (ih h)

theorem gamma_strict {i j : Nat} (h : i < j) (hi : gamma s a i < s) :
    gamma s a i < gamma s a j := Nat.lt_of_lt_of_le (gamma_next hi) (gamma_mono h)

theorem base_good (h : gamma s a H < s) : Good s H (gamma s a) :=
  ⟨h, fun _ _ hij hj => gamma_strict hij (Nat.lt_of_le_of_lt
    (gamma_mono (Nat.le_trans (Nat.le_of_lt hij) hj)) h)⟩

def repeatRow (s a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => comp s a (repeatRow s a n)

theorem rep_act (s a n t : Nat) :
    act s (repeatRow s a (n+1)) t = act s a (act s (repeatRow s a n) t) := by
  rw [repeatRow, act_comp]

theorem rep_gamma (s a i k : Nat) :
    act s (repeatRow s a i) (gamma s a k) = gamma s a (k+i) := by
  induction i with
  | zero => exact act_zero (gamma_le s a k)
  | succ i ih => rw [rep_act, ih, ← Nat.add_assoc]; rfl

theorem rep_fix {u : Nat} (hu : u ≤ s) (hf : Fix s a u) (n : Nat) :
    Fix s (repeatRow s a n) u := by
  intro i hi
  induction n with
  | zero => exact act_zero (Nat.le_trans (Nat.le_of_lt hi) hu)
  | succ n ih => rw [rep_act, ih, hf _ hi]

def Rho (s a i : Nat) : Nat := table s (repeatRow s a i) a

theorem rho_fix (s a i : Nat) : Fix s (Rho s a i) (gamma s a i) := by
  have h := fix_lift (v_le s a) (act_fix_below s a) (repeatRow s a i)
  have e : act s (repeatRow s a i) (v s a) = gamma s a i := by
    change act s (repeatRow s a i) (gamma s a 0) = _
    simpa only [Nat.zero_add] using rep_gamma s a i 0
  rw [e] at h
  exact h

theorem rho_gamma (s a : Nat) {i k : Nat} (h : i ≤ k) :
    act s (Rho s a i) (gamma s a k) = gamma s a (k+1) := by
  have hh := act_intertwine s (repeatRow s a i) a (gamma s a (k-i))
  rw [rep_gamma, Nat.sub_add_cancel h] at hh
  rw [Rho, hh]
  change act s (repeatRow s a i) (gamma s a (k-i+1)) = _
  rw [rep_gamma, show k-i+1+i = k+1 by omega]

theorem rho_pow (s a : Nat) {i k : Nat} (h : i ≤ k) (n : Nat) :
    act s (repeatRow s (Rho s a i) n) (gamma s a k) = gamma s a (k+n) := by
  induction n with
  | zero => exact act_zero (gamma_le _ _ _)
  | succ n ih =>
    rw [rep_act, ih, rho_gamma _ _ (by omega : i ≤ k+n), Nat.add_assoc]

/-- u₀=H+1, u_{r+1}=H·2^r. -/
def width (H : Nat) : Nat → Nat
  | 0 => H+1
  | r+1 => H*2^r

def total (H : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => H*2^r+1

theorem total_succ (H r : Nat) : total H (r+1) = total H r + width H r := by
  cases r with
  | zero => simp [width,total]
  | succ r =>
    simp only [width,total,Nat.pow_succ,← Nat.mul_assoc]
    omega

def partialRow (s a H : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => comp s (partialRow s a H r) (repeatRow s (Rho s a r) (width H r))

def jumpRow (s a H : Nat) : Nat := partialRow s a H (H+1)

theorem partial_lt (s a H r : Nat) : partialRow s a H r < 2^s := by
  cases r with
  | zero => exact Nat.two_pow_pos _
  | succ r => exact comp_lt _ _ _

theorem partial_step (s a H r t : Nat) :
    act s (partialRow s a H (r+1)) t =
      act s (partialRow s a H r) (act s (repeatRow s (Rho s a r) (width H r)) t) := by
  rw [partialRow, act_comp]

theorem partial_fix (s a H r : Nat) : Fix s (partialRow s a H r) (gamma s a 0) := by
  intro i hi
  induction r with
  | zero => exact act_zero (Nat.le_of_lt (Nat.lt_of_lt_of_le hi (gamma_le _ _ _)))
  | succ r ih =>
    have h := rep_fix (gamma_le _ _ _) (rho_fix s a r) (width H r)
    rw [partial_step, h i (Nat.lt_of_lt_of_le hi (gamma_mono (Nat.zero_le r))), ih]

theorem partial_high (s a H r k : Nat) (h : r ≤ k+1) :
    act s (partialRow s a H r) (gamma s a k) = gamma s a (k+total H r) := by
  induction r generalizing k with
  | zero => exact act_zero (gamma_le _ _ _)
  | succ r ih =>
    rw [partial_step, rho_pow s a (by omega : r ≤ k), ih _ (by omega), total_succ,
        show k + width H r + total H r = k + (total H r + width H r) by omega]

theorem partial_low (s a H : Nat) {i r t : Nat} (h : i < r) (hrt : r ≤ t) :
    act s (partialRow s a H t) (gamma s a i) = act s (partialRow s a H r) (gamma s a i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases he : r = t+1
    · rw [he]
    rw [partial_step, ← ih (by omega)]
    by_cases hi : gamma s a i < s
    · rw [rep_fix (gamma_le _ _ _) (rho_fix s a t) _ _ (gamma_strict (by omega) hi)]
    have h₁ := gamma_le s a i
    rw [show gamma s a i = s by omega, act_top]

theorem jump_entry {i : Nat} (hi : i ≤ H) (s a : Nat) :
    act s (jumpRow s a H) (gamma s a i) = gamma s a (i+total H (i+1)) := by
  rw [jumpRow, partial_low s a H (Nat.lt_succ_self i) (Nat.succ_le_succ hi),
      partial_high _ _ _ _ _ (Nat.le_refl _)]

theorem jump_guard {i : Nat} (hi : i < H) (s a : Nat) :
    act s (partialRow s a H (i+1)) (act s (jumpRow s a H) (gamma s a i)) =
      act s (jumpRow s a H) (gamma s a (i+1)) := by
  rw [jump_entry (Nat.le_of_lt hi), jumpRow,
      partial_low s a H (Nat.lt_succ_self (i+1)) (Nat.succ_le_succ hi), partial_step s a H (i+1),
      rho_pow s a (Nat.le_refl (i+1))]
  rw [total, width, show i + (H*2^i + 1) = i+1 + H*2^i by omega]

theorem initial_edge (h : gamma s a (H+total H (H+1)) < s) :
    Edge s H (gamma s a) (image s (jumpRow s a H) (gamma s a)) := by
  have h₀ := Nat.lt_of_le_of_lt (gamma_mono (Nat.le_add_right H _)) h
  have good := base_good h₀
  have top : act s (jumpRow s a H) (gamma s a H) < s := by
    rw [jump_entry (Nat.le_refl H)]; exact h
  refine ⟨good, good.map top, ?_, ?_⟩
  · unfold image
    rw [jump_entry (Nat.zero_le H), total, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
    exact gamma_next h₀
  · intro i hi
    refine ⟨partialRow s a H (i+1), partial_lt _ _ _ _, partial_fix _ _ _ _, ?_,
      Nat.le_of_eq (jump_guard hi s a)⟩
    intro j hj
    exact (partial_low s a H (by omega : j < i+1) (by omega : i+1 ≤ H+1)).symm

end Laver.Columns
