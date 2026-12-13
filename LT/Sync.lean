import LT.StepRows

/-! Lemma 4.2. Construct the entire synchronous chain within one finite table. -/
namespace Laver.Columns

variable {s H a len : Nat}

def stage (s a H : Nat) : Nat → Col
  | 0 => gamma s a
  | j+1 => image s (jumpRow s a H) (stage s a H j)

theorem stage_next (s a H j : Nat) : stage s a H (j+1) =
    image s (jumpRow s a H) (stage s a H j) := rfl

theorem stage_le (s a H j i : Nat) : stage s a H j i ≤ s := by
  cases j with
  | zero => exact gamma_le _ _ _
  | succ => exact act_le _ _ _

theorem stage_top (s a H j : Nat) :
    stage s a H j H = gamma s a (H + j * total H (H+1)) := by
  induction j with
  | zero => simp [stage]
  | succ j ih =>
    rw [stage_next, image, ih, jumpRow, partial_high _ _ _ _ _ (by omega),
      Nat.succ_mul, Nat.add_assoc]

theorem stage_rep (s a H j k : Nat) :
    image s (repeatRow s (jumpRow s a H) k) (stage s a H j) = stage s a H (j+k) := by
  induction k with
  | zero =>
    funext i
    exact act_zero (stage_le _ _ _ _ _)
  | succ k ih =>
    rw [repeatRow, image_comp, ih, ← Nat.add_assoc, stage_next s a H (j+k)]

theorem stage_edges {n : Nat} (h : gamma s a (H + n * total H (H+1)) < s) :
    ∀ j, j < n → Edge s H (stage s a H j) (stage s a H (j+1)) := by
  have ht (i : Nat) (hi : i ≤ n) : stage s a H i H < s := by
    rw [stage_top]
    exact Nat.lt_of_le_of_lt (gamma_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) H)) h
  intro j hj
  induction j with
  | zero =>
    have h₁ := ht 1 hj
    rw [stage_top, Nat.one_mul] at h₁
    exact initial_edge h₁
  | succ j ih =>
    exact (ih (by omega)).map (a:=jumpRow s a H) (ht (j+1+1) hj)

def syncRow (s a H : Nat) : Nat :=
  table s (jumpRow s a H) (repeatRow s (jumpRow s a H) 4)

theorem sync_fix (s a H : Nat) : Fix s (syncRow s a H) (stage s a H 1 0) :=
  fix_lift (gamma_le _ _ _) (rep_fix (gamma_le _ _ _) (partial_fix s a H (H+1)) 4)
    (jumpRow s a H)

theorem sync_jump (s a H j : Nat) (hj : 1 ≤ j) :
    image s (syncRow s a H) (stage s a H j) = stage s a H (j+4) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [syncRow, stage_next s a H j, image_intertwine, stage_rep,
      show j+1+4=j+4+1 by omega, stage_next s a H (j+4)]

/-- Stronger data than just the final length-len path. C 0 is the base,
C 1 through C 8 are reserved columns, and the main chain starts at C 9. -/
structure Ladder (s H len : Nat) (B : Col) (P : Nat) (C : Nat → Col) : Prop where
  start : C 0 = B
  edges : ∀ j, j < 9+4*len → Edge s H (C j) (C (j+1))
  small : P < 2^s
  fixed : Fix s P (C 1 0)
  jump : ∀ j, 1 ≤ j → j+4 ≤ 9+4*len → image s P (C j) = C (j+4)

def cost (H len : Nat) := H + (9+4*len) * total H (H+1)

theorem cost_eq (H len : Nat) :
    cost H len = H + (1 + 4*(2+len)) * (1 + H*2^H) := by
  unfold cost
  rw [total, Nat.add_comm (H*2^H), show 9+4*len = 1+4*(2+len) by omega]

theorem ladder_of_orbit (h : gamma s a (cost H len) < s) :
    Ladder s H len (gamma s a) (syncRow s a H) (stage s a H) :=
  ⟨rfl, stage_edges h, table_lt _ _ _, sync_fix _ _ _, fun j hj _ => sync_jump _ _ _ j hj⟩

theorem ladder_of_CL (h : CL) (H len : Nat) :
    ∃ s a P C, 1 ≤ s ∧ 0 < a ∧ a < 2^s ∧ gamma s a H < s ∧
      Ladder s H len (gamma s a) P C := by
  obtain ⟨s,a,hs,ha,hb,ho⟩ := h (cost H len)
  have hm : H ≤ cost H len := Nat.le_add_right _ _
  exact ⟨s,a,_,_,hs,ha,hb,Nat.lt_of_le_of_lt (gamma_mono hm) ho,ladder_of_orbit ho⟩

def mainPath (C : Nat → Col) (i : Nat) : Col := C (9+4*i)

structure Sync (s H len : Nat) (B : Col) (P : Nat) (T : Nat → Col) : Prop where
  row : P < 2^s
  member : Fix s P (B H + 1)
  usable : ∀ i, i ≤ len → Edge s H B (T i)
  edges : ∀ i, i < len → Edge s H (T i) (T (i+1))
  move : ∀ i, i < len → image s P (T i) = T (i+1)

theorem Ladder.path {B : Col} {P : Nat} {C : Nat → Col} (h : Ladder s H len B P C) :
    Sync s H len B P (mainPath C) := by
  refine ⟨h.small, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hs := (h.edges 0 (by omega)).sep
    rw [h.start] at hs
    exact h.fixed i (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) hs)
  · intro i hi
    rw [← h.start]
    exact Edge.along h.edges (by omega : 0 < 9+4*i) (by omega)
  · intro i hi
    exact Edge.along h.edges (by omega : 9+4*i < 9+4*(i+1)) (by omega)
  · intro i hi
    unfold mainPath
    rw [h.jump _ (by omega) (by omega), show 9+4*i+4 = 9+4*(i+1) by omega]

theorem LT_synchronous (h : LT) (H len : Nat) :
    ∃ s P C, 1 ≤ s ∧ gamma s 1 H < s ∧
      Ladder s H len (gamma s 1) P C ∧ Sync s H len (gamma s 1) P (mainPath C) := by
  obtain ⟨s,hs,ho⟩ := LT_fixed_row h (cost H len)
  have hm : H ≤ cost H len := Nat.le_add_right _ _
  have hL := ladder_of_orbit (H:=H) (len:=len) ho
  exact ⟨s,_,_,hs,Nat.lt_of_le_of_lt (gamma_mono hm) ho,hL,hL.path⟩

end Laver.Columns
