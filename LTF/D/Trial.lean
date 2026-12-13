import LTF.D.Cells

/-! Short edges use all rows. The value s represents failure to reach an endpoint. -/
namespace LTF.D

open Laver Laver.Columns

def Walk (s K : Nat) (B : Col) : Nat → Col → Prop
  | 0, T => T = B
  | n+1, T => ∃ S, Walk s K B n S ∧ Edge s K S T

def Ends (s H : Nat) (B : Col) (n x : Nat) : Prop :=
  ∃ T, Walk s (H-1) B n T ∧ T (H-1) = x

open Classical in
noncomputable def leastBelow (R : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k+1 => if ∃ i, i < k ∧ R i then leastBelow R k else if R k then k else k+1

theorem leastBelow_spec (R : Nat → Prop) (s : Nat) :
    (leastBelow R s = s ∨ R (leastBelow R s)) ∧ leastBelow R s ≤ s ∧
    ∀ i, i < s → R i → leastBelow R s ≤ i := by
  induction s with
  | zero => exact ⟨.inl rfl, Nat.le_refl _, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ k ih =>
    rw [leastBelow]
    split
    · rename_i h
      obtain ⟨i,hi,hr⟩ := h
      have hl := ih.2.2 i hi hr
      refine ⟨.inr (ih.1.resolve_left (by omega)), by omega, ?_⟩
      intro j hj hjr
      by_cases lt : j < k
      · exact ih.2.2 j lt hjr
      · omega
    · rename_i h
      have eq (i : Nat) (hi : i < k+1) (hr : R i) : i = k := by
        apply Classical.byContradiction
        intro he
        exact h ⟨i,by omega,hr⟩
      split
      · rename_i hk
        exact ⟨.inr hk, by omega, fun i hi hr => Nat.le_of_eq (eq i hi hr).symm⟩
      · rename_i hk
        refine ⟨.inl rfl, Nat.le_refl _, ?_⟩
        intro i hi hr
        exact False.elim (hk ((eq i hi hr) ▸ hr))

noncomputable def e (s H : Nat) (B : Col) (n : Nat) :=
  leastBelow (Ends s H B n) s

variable {s H len P n t : Nat} {B T : Col}

theorem e_lt_iff (ht : t ≤ s) :
    e s H B n < t ↔ ∃ U, Walk s (H-1) B n U ∧ U (H-1) < t := by
  have spec := leastBelow_spec (Ends s H B n) s
  unfold e
  constructor
  · intro h
    obtain ⟨U,hu,he⟩ := spec.1.resolve_left (by omega)
    exact ⟨U,hu,by rw [he]; exact h⟩
  · rintro ⟨U,hu,h⟩
    exact Nat.lt_of_le_of_lt (spec.2.2 _ (Nat.lt_of_lt_of_le h ht) ⟨U,hu,rfl⟩) h

theorem e_zero (hb : Good s H B) : e s H B 0 = B (H-1) := by
  have lt := hb.lt (Nat.sub_le H 1)
  have spec := leastBelow_spec (Ends s H B 0) s
  have le := spec.2.2 _ lt ⟨B,rfl,rfl⟩
  obtain ⟨U,hu,he⟩ := spec.1.resolve_left (by omega)
  change U = B at hu
  subst U
  exact he.symm

theorem usable_zero (h : Edge s H B T) : e s H B 0 < T 0 := by
  rw [e_zero h.src]
  exact h.before (Nat.sub_le H 1) (Nat.zero_le _)

structure Trial (s H len a P : Nat) (path : Nat → Col) (c d : Cell) : Prop where
  level : 1 ≤ s
  nonzero : 0 < a
  row : a < 2^s
  height : 6 ≤ H
  length : 1 ≤ len
  fits : len ≤ H
  orbit : gamma s a H < s
  chain : Sync s H len (gamma s a) P path
  cells : PairAt s (gamma s a H) P (path 0) c d

def Admits (s H a : Nat) (path : Nat → Col) (x : Nat) :=
  e s H (gamma s a) x < path 0 0

variable {a : Nat} {path : Nat → Col} {c d : Cell}

theorem Trial.zero (w : Trial s H len a P path c d) : Admits s H a path 0 :=
  usable_zero (w.chain.usable 0 (Nat.zero_le _))

theorem Trial.moveRange (w : Trial s H len a P path c d)
    {i k : Nat} (hi : i < len) (hk : k ≤ H) : act s P (path i k) < s := by
  change image s P (path i) k < s
  rw [w.chain.move i hi]
  exact (w.chain.usable (i+1) hi).dst.lt hk

theorem LT_trial_at (h : Laver.LT) (hl : 1 ≤ len) (hh : 6 ≤ H) (hf : len ≤ H) :
    ∃ s P C, Trial s H len 1 P (mainPath C) (firstCell C) (secondCell C) ∧
      Admits s H 1 (mainPath C) 0 := by
  obtain ⟨s,P,C,hs,ho,L,w⟩ := LT_synchronous h H len
  have t : Trial s H len 1 P (mainPath C) (firstCell C) (secondCell C) :=
    ⟨hs, by decide, Nat.one_lt_two_pow (by omega), hh, hl, hf, ho, w, ladder_pair hh L⟩
  exact ⟨s,P,C,t,t.zero⟩

theorem LT_trial (h : Laver.LT) (len : Nat) (hl : 1 ≤ len) :
    ∃ s P path c d, Trial s (max 6 len) len 1 P path c d ∧
      Admits s (max 6 len) 1 path 0 := by
  obtain ⟨s,P,C,w,h0⟩ := LT_trial_at h hl (Nat.le_max_left 6 len) (Nat.le_max_right 6 len)
  exact ⟨s,P,_,_,_,w,h0⟩

end LTF.D
