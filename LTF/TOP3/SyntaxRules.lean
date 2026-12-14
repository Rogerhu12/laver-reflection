import LTF.TOP3.SyntaxSeen
import LTF.TOP3.CommandLocal

/-! Equal budgets on the two premises of an MP. A denial of the
minor is itself rejected at the code of its opposite, which already
lies below the major implication. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.I.References LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {d n k a u i : M} {C : M → M → Prop}

structure Rates (d : M) (C : M → M → Prop) (k : M) : Prop where
  expressed : Definable₂ C
  weaken : ∀ {n m q}, C n q → le n m → C m q
  mp : ∀ {n a q}, lt (impCode a q) d → C n (impCode a q) → C n a → C (add n k) q
  gen : ∀ {n a x}, lt (allCode x a) d → C n a → C (add n k) (allCode x a)

theorem lessFlip (a u : M) : lt (opposite a) (arrow a u) := by
  refine pair_lt_pair (num_lt.mpr (by decide : 2 < 3)) ?_
  exact mul_lt_mul_of_pos_left
    (succ_lt_succ (mul_lt_mul_of_pos_left (pair_pos u (num 0)) zero_lt_two))
    (two_pow_pos a)

theorem rates {F : Frame M W} {D : Test F} {s : M → Sign F} {R : M → W → W → Prop}
    (f : Logic d D s R) : Rates d (Command.Valid D s) (num 2) where
  expressed := f.expressed
  weaken := fun h l => Closes.weaken h l
  mp := by
    intro n a q l major minor w v step bad
    have low := lt_trans (lessFlip a q) l
    have second : Reject (s a).neg (s (opposite a)).neg := by
      rw [← f.flip low]
      exact (s _).reject
    have yes : Closes (S n) ((D.both (s q).neg).both (s a).pos) := by
      intro x z e h
      exact Reject.recover (C := s (arrow a q)) (f.imp l) major e ⟨h.1.1,h.2,h.1.2⟩
    have no : Closes (S n) ((D.both (s q).neg).both (s a).neg) := by
      intro x z e h
      exact Closes.weaken minor (le_of_lt (lt_succ_self _)) e ⟨h.1.1,h.2⟩
    rw [numeral 1,numeral 0,add_succ,add_succ,add_zero] at step
    exact (s a).reject.branch second yes no step bad
  gen := by
    intro n a x l body w z step bad
    have b : le (S n) (add n (num 2)) := by
      rw [numeral 1,numeral 0,add_succ,add_succ,add_zero]
      exact le_of_lt (lt_succ_self _)
    exact Closes.weaken (f.calculus.rules.gen body x l) b step bad

def payment (o k r : M) := add o (mul (add r r) k)

theorem paymentZero (o k : M) : payment o k (num 0) = o := by
  rw [payment,add_zero,zero_mul,add_zero]

theorem paymentNext (o k r : M) :
    payment o k (S r) = add (add (payment o k r) k) k := by
  rw [payment,payment,succ_add,add_succ,succ_mul,succ_mul,← add_assoc,← add_assoc]

theorem paymentMono (o k : M) (h : le a u) : le (payment o k a) (payment o k u) :=
  add_le_add_left (mul_le_mul_right (Wire.plusMono h h) _) _

#print axioms rates
#print axioms paymentNext
end LTF.TOP3.Command.Syntax
