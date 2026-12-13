import LTF.B.Terms
import LTF.B.Order

/-!
# Derivations for numerical terms

The right operands of addition, multiplication and exponentiation are
unrolled using their Peano equations. Equality congruences are obtained
with object-language equality elimination. These are syntactic proofs
in any context, including contexts with unused variables.
-/
namespace LTF.B.Raw
open Laver.Arith
open LTF.B.Internal

variable {n : Nat} {Γ : Context n}

private theorem plug_ground (a b : Term n) : a.lift.sub (Sub.plug b) = a := by
  induction a <;> simp_all [Term.lift, Term.sub, Sub.plug]

theorem mul_congr {a b c d : Term n} (h : Proof Γ (.eq a b)) (k : Proof Γ (.eq c d)) :
    Proof Γ (.eq (.mul a c) (.mul b d)) := by
  have h' := Proof.replace (.eq (.mul a.lift c.lift) (.mul (.var 0) c.lift)) h
  have k' := Proof.replace (.eq (.mul a.lift c.lift) (.mul b.lift (.var 0))) k
  simp only [Form.inst, Form.sub, Term.sub, plug_ground] at h' k'
  exact k' (h' (.refl _))

theorem pow_congr {a b c d : Term n} (h : Proof Γ (.eq a b)) (k : Proof Γ (.eq c d)) :
    Proof Γ (.eq (.pow a c) (.pow b d)) := by
  have h' := Proof.replace (.eq (.pow a.lift c.lift) (.pow (.var 0) c.lift)) h
  have k' := Proof.replace (.eq (.pow a.lift c.lift) (.pow b.lift (.var 0))) k
  simp only [Form.inst, Form.sub, Term.sub, plug_ground] at h' k'
  exact k' (h' (.refl _))

theorem add_eq (a b : Nat) :
    Proof Γ (.eq (.add (.num a) (.num b)) (.num (a+b))) := by
  induction b with
  | zero => exact .base (.add0 _)
  | succ b ih =>
    exact Order.chainEq (Order.addEq (.refl _) (.base (.numeral b)))
      (Order.chainEq (.base (.addS _ _))
        (Order.chainEq (Order.nextEq ih) (Order.flipEq (.base (.numeral (a+b))))))

theorem mul_eq (a b : Nat) :
    Proof Γ (.eq (.mul (.num a) (.num b)) (.num (a*b))) := by
  induction b with
  | zero => exact .base (.mul0 _)
  | succ b ih =>
    rw [Nat.mul_succ]
    exact Order.chainEq (mul_congr (.refl _) (.base (.numeral b)))
      (Order.chainEq (.base (.mulS _ _))
        (Order.chainEq (Order.addEq ih (.refl _)) (add_eq _ _)))

theorem pow_eq (a b : Nat) :
    Proof Γ (.eq (.pow (.num a) (.num b)) (.num (a^b))) := by
  induction b with
  | zero => exact .base (.pow0 _)
  | succ b ih =>
    rw [Nat.pow_succ]
    exact Order.chainEq (pow_congr (.refl _) (.base (.numeral b)))
      (Order.chainEq (.base (.powS _ _))
        (Order.chainEq (mul_congr ih (.refl _)) (mul_eq _ _)))

theorem pair_eq (a b : Nat) :
    Proof Γ (.eq (pairT (.num a) (.num b)) (.num (cons a b))) :=
  Order.chainEq (mul_congr (pow_eq 2 a)
    (Order.chainEq (Order.addEq (mul_eq 2 b) (.refl _)) (add_eq (2*b) 1)))
    (mul_eq (2^a) (2*b+1))

theorem ground_eq (t : Term 0) (σ : Laver.Arith.Sub 0 n) :
    Proof Γ (.eq (t.sub σ) (.num (t.eval empty))) := by
  induction t with
  | var i => exact Fin.elim0 i
  | num a => exact .refl _
  | add _ _ ih jh => exact Order.chainEq (Order.addEq ih jh) (add_eq _ _)
  | mul _ _ ih jh => exact Order.chainEq (mul_congr ih jh) (mul_eq _ _)
  | pow _ _ ih jh => exact Order.chainEq (pow_congr ih jh) (pow_eq _ _)

theorem ne_num {a b : Nat} (h : a ≠ b) :
    Proof Γ (.neg (.eq (.num a) (.num b))) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => contradiction
    | succ b =>
      exact Proof.negI (Order.chainEq (Order.flipEq (.base (.numeral b)))
        (Order.flipEq (.here _ _))) (.base (.nz _))
  | succ a ih =>
    cases b with
    | zero =>
      exact Proof.negI (Order.chainEq (Order.flipEq (.base (.numeral a)))
        (.here _ _)) (.base (.nz _))
    | succ b =>
      refine Proof.negI ?_ ((ih (b := b) (by omega)).more _)
      exact Proof.mp (.base (.inj _ _))
        (Order.chainEq (Order.flipEq (.base (.numeral a)))
          (Order.chainEq (.here _ _) (.base (.numeral b))))

theorem le_num {a b : Nat} (h : a ≤ b) :
    Proof Γ (Order.le (.num a) (.num b)) := by
  apply Order.witness (.num (b-a))
  have ha := add_eq (Γ := Γ) a (b-a)
  rw [Nat.add_sub_of_le h] at ha
  exact Order.flipEq ha

end LTF.B.Raw
