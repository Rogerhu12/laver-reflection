import LTF.TOP3.CommandPaid
import LTF.RULES.MatrixSourceOuter

/-! On a single sign table, the costs of all initial lines may be
multiplied by the same internal positive integer. Induction still runs
over the original proof segments. For a translated conclusion the final
two steps yield a positive sign on the actual path, without another
choice of column, alphabet, trial, or certificate. -/
namespace LTF.RULES.LongTrial
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.I.References LTF.LA2.Checker LTF.B.HeadCheck

variable {M W : Type} [Ops M] [IsPA M]
  {d n m b q a u o x y : M} {F : Frame M W}
  {D : Test F} {s : M → Sign F} {R : M → W → W → Prop}

def time (b n : M) := mul (S b) n

theorem grows (b n : M) : le n (time b n) :=
  le_mul_of_pos_left (zero_lt_succ _) _

theorem nextTime (b n : M) : le (S (time b n)) (time b (S n)) := by
  unfold time
  rw [mul_succ,add_succ]
  exact Wire.succMono (le_add_right ..)

theorem bothTime (b n m : M) :
    le (Wire.bill (time b n) (time b m)) (time b (Wire.bill n m)) := by
  have sum : add (time b n) (time b m) = time b (add n m) := (mul_add ..).symm
  rw [Wire.bill,Wire.bill,sum]
  exact le_trans (Wire.succMono (nextTime b _)) (nextTime b _)

theorem longer {P : M → M → Prop} (r : Wire.Rules d P) (b : M) :
    Wire.Rules d (fun n c => P (time b n) c) where
  expressed := app₂ r.expressed (dt_mul (dt_const (S b)) (dt_var 0)) (dt_var 1)
  weaken := fun h l => r.weaken h (mul_le_mul_left l (S b))
  mp := fun l h k => r.weaken (r.mp l h k) (bothTime b _ _)
  gen := fun h i l => r.weaken (r.gen h i l) (nextTime b _)

private theorem originEq {v : M} (e : singleton q o = row x (one 0 y) v) : o = y := by
  have same := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact (pair_inj (pair_inj same).2).1

private theorem notDerived {v z : M} {k : Nat} (ne : 0 ≠ k)
    (e : singleton q o = row x (three k y z u) v) : False := by
  have same := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact ne (num_inj.mp (pair_inj same).1)

/-- The three difficult logical tags, as well as the easy tags, are all
paid by the original transport proof on this table. Only the two raw
nonlogical tags can produce a negative sign on a long continuation. -/
theorem initial (logic : Logic d D s R) (tr : Transport d D s R)
    (hit : Wire.Occurs d q o) (ok : Checked (singleton q o) q) :
    Valid D s (singleton q o) q ∨ (∃ z, o = one 7 z) ∨ ∃ m, o = one 8 m := by
  have tag : Head (singleton q o) :=
    checkedHead (ext (singleton q o) (ext q Fin.elim0)) (.var 0) (.var 1) ok
  have split (t : M) (current : Head t) (e : singleton q o = t) :
      Valid D s (singleton q o) q ∨ (∃ z, o = one 7 z) ∨ ∃ m, o = one 8 m := by
    cases current with
    | logic _ _ _ _ h =>
      have eq := originEq e
      rw [eq] at hit ok ⊢
      exact .inl (logical logic tr h hit ok)
    | zf _ _ z => exact .inr (.inl ⟨z,originEq e⟩)
    | scheme _ _ m => exact .inr (.inr ⟨m,originEq e⟩)
    | mp _ _ _ _ _ => exact (notDerived (k := 1) (by decide) e).elim
    | gen _ _ _ _ _ => exact (notDerived (k := 2) (by decide) e).elim
  exact split _ tag rfl

/-- No future action is needed to see this positive sign. -/
theorem positive (logic : Logic d D s R)
    (outer : MatrixSourceOuter.Outer q) (low : lt q d)
    (paid : Valid D s n q) {w z : W}
    (path : F.Step (S (S n)) w z) (start : D w) : (s q).pos z := by
  have form : ∃ X : Test F, Reject X (s q).pos := by
    rcases outer with ⟨a,rfl⟩ | ⟨a,c,rfl⟩
    · change ∃ X : Test F, Reject X (s (opposite a)).pos
      rw [logic.flip (a := a) low]
      exact ⟨_,(s a).reject⟩
    · exact ⟨_,logic.imp (a := a) (b := c) low⟩
  obtain ⟨X,rule⟩ := form
  exact rule.abstracted (rule.recover (C := s q) paid) path start

def Obstruction (d b : M) (D : Test F) (s : M → Sign F) (u o : M) :=
  Wire.Occurs d u o ∧ Checked (singleton u o) u ∧
    ∃ w z : W, F.Step (time b (singleton u o)) w z ∧ D w ∧ (s u).neg w

def Output (d b q : M) (D : Test F) (s : M → Sign F) :=
  ∀ w z : W, F.Step (S (S (time b d))) w z → D w → (s q).pos z

theorem terminal (logic : Logic d D s R) (tr : Transport d D s R)
    (proof : Checked d q) (outer : MatrixSourceOuter.Outer q) (b : M) :
    (∃ u o, Obstruction d b D s u o ∧ ((∃ z, o = one 7 z) ∨ ∃ m, o = one 8 m)) ∨
      Output d b q D s := by
  by_cases defect : ∃ u o, Obstruction d b D s u o ∧
      ((∃ z, o = one 7 z) ∨ ∃ m, o = one 8 m)
  · exact .inl defect
  right
  have paid : Wire.Each d (fun n c => Valid D s (time b n) c) := by
    intro u o hit ok
    rcases initial logic tr hit ok with valid | tag
    · exact Closes.weaken valid (grows b _)
    intro w z path bad
    exact defect ⟨u,o,⟨hit,ok,w,z,path,bad⟩,tag⟩
  have endPaid : Valid D s (time b d) q := by
    intro w z path bad
    exact Wire.conclude (longer logic.calculus.rules b) paid proof path bad
  intro w z path start
  exact positive logic outer (Wire.checkedLow proof) endPaid path start

#print axioms longer
#print axioms initial
#print axioms positive
#print axioms terminal
end LTF.RULES.LongTrial
