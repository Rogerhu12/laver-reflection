import LT.Sync

/-! Two separated positive cells on the same initial column. -/
namespace LTF.D

open Laver Laver.Columns

structure Cell where
  p : Nat
  a : Fin 6 → Nat

def Cell.map (s P : Nat) (c : Cell) : Cell :=
  ⟨act s P c.p, fun i => act s P (c.a i)⟩

def Cell.below (c d : Cell) : Prop := c.a 5 < d.p

structure Positive (base t : Nat) (c : Cell) : Prop where
  spare : base < c.p
  gap : c.p < c.a 0
  inc : ∀ i j : Fin 6, i < j → c.a i < c.a j
  last : c.a 5 < t

def InAct (s base P : Nat) : Prop := P < 2^s ∧ Fix s P (base + 1)

structure EligibleBy (s base : Nat) (T : Col) (c : Cell) (Q : Nat) : Prop where
  allowed : InAct s base Q
  fixed : Fix s Q (c.a 0)
  hit : ∀ i : Fin 6, act s Q (c.a i) = T i.val
  guard : act s Q (T 5) ≤ T 6

def Eligible (s base : Nat) (T : Col) (c : Cell) : Prop :=
  ∃ Q, EligibleBy s base T c Q

structure PairAt (s base P : Nat) (T : Col) (c d : Cell) : Prop where
  left : Positive base (T 0) c
  right : Positive base (T 0) d
  source : Eligible s base T c
  target : Eligible s base T d
  strict : c.below d
  fixed : Fix s P c.p
  transport : Cell.map s P c = d

def cutCell (S U : Col) : Cell := ⟨S 0, fun i => U i.val⟩

variable {s H len P : Nat} {B S U T : Col} {C : Nat → Col}

theorem cut_positive (hH : 6 ≤ H) (b : Edge s H B S)
    (e : Edge s H S U) (f : Edge s H U T) :
    Positive (B H) (T 0) (cutCell S U) := by
  refine ⟨b.sep, e.before (Nat.zero_le _) (Nat.zero_le _), ?_,
    f.before (by change 5 ≤ H; omega) (Nat.zero_le _)⟩
  intro i j hij
  exact e.dst.strict i.val j.val hij (Nat.le_trans (Nat.le_of_lt j.isLt) hH)

theorem cut_eligible (hH : 6 ≤ H) (b : Edge s H B U)
    (f : Edge s H U T) (S : Col) :
    Eligible s (B H) T (cutCell S U) := by
  obtain ⟨Q,hQ⟩ := f.atPos 5 (by omega)
  refine ⟨Q, ⟨hQ.small, ?_⟩, hQ.fix, ?_, hQ.guard⟩
  · intro i hi
    exact hQ.fix i (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) b.sep)
  · intro i
    exact hQ.agree i.val (Nat.le_of_lt_succ i.isLt)

def firstCell (C : Nat → Col) : Cell := cutCell (C 1) (C 2)
def secondCell (C : Nat → Col) : Cell := cutCell (C 5) (C 6)

theorem ladder_pair (hH : 6 ≤ H) (L : Ladder s H len B P C) :
    PairAt s (B H) P (mainPath C 0) (firstCell C) (secondCell C) := by
  have link (i j : Nat) (h : i < j) (hj : j ≤ 9) : Edge s H (C i) (C j) :=
    Edge.along L.edges h (by omega)
  have start (j : Nat) (hj : 0 < j) (h9 : j ≤ 9) : Edge s H B (C j) := by
    rw [← L.start]
    exact link 0 j hj h9
  change PairAt s (B H) P (C 9) (cutCell (C 1) (C 2)) (cutCell (C 5) (C 6))
  refine ⟨cut_positive hH (start 1 (by decide) (by decide))
    (link 1 2 (by decide) (by decide)) (link 2 9 (by decide) (by decide)),
    cut_positive hH (start 5 (by decide) (by decide))
    (link 5 6 (by decide) (by decide)) (link 6 9 (by decide) (by decide)),
    cut_eligible hH (start 2 (by decide) (by decide))
      (link 2 9 (by decide) (by decide)) _,
    cut_eligible hH (start 6 (by decide) (by decide))
      (link 6 9 (by decide) (by decide)) _,
    ?_, L.fixed, ?_⟩
  · change C 2 5 < C 5 0
    exact (link 2 5 (by decide) (by decide)).before (by omega) (Nat.zero_le _)
  · change cutCell (image s P (C 1)) (image s P (C 2)) = _
    rw [L.jump 1 (by decide) (by omega), L.jump 2 (by decide) (by omega)]

variable {c d : Cell} {base Q : Nat}

theorem Positive.within (h : Positive base (T 0) c) (ht : Good s H T) :
    c.p < s ∧ ∀ i, c.a i < s := by
  have last := Nat.lt_trans h.last (ht.lt (Nat.zero_le _))
  have all (i : Fin 6) : c.a i < s := by
    by_cases hi : i = 5
    · rw [hi]; exact last
    · exact Nat.lt_trans (h.inc i 5 (by omega)) last
  exact ⟨Nat.lt_trans h.gap (all 0), all⟩

theorem PairAt.range (h : PairAt s base P T c d) (ht : Good s H T) :
    act s P c.p < s ∧ ∀ i, act s P (c.a i) < s := by
  have hd := h.right.within ht
  rw [← h.transport] at hd
  exact hd

theorem EligibleBy.range (w : EligibleBy s base T c Q) (ht : Good s H T)
    (hH : 6 ≤ H) :
    (∀ i, act s Q (c.a i) < s) ∧ act s Q (T 5) < s := by
  refine ⟨?_, Nat.lt_of_le_of_lt w.guard (ht.lt hH)⟩
  intro i
  rw [w.hit]
  exact ht.lt (Nat.le_trans (Nat.le_of_lt i.isLt) hH)

end LTF.D
