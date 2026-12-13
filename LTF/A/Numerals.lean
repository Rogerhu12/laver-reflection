import LTF.A.Outer
import LTF.A.Order

/-!
# Numeral calculations as PA derivations

The symbols for successive numerals are related by Peano.numeral. In
particular, passing from a numeral to a successor in an order judgment
requires an equality substitution. Normalization proves the equality in
the calculus by recursion on the term and on the right hand operand of
each arithmetic operation.
-/
namespace LTF.A.Outer
open Laver.Arith

variable {n : Nat} {Γ : Context n} {s t u v : Term n}

theorem symm (h : Proof Γ (.eq s t)) : Proof Γ (.eq t s) := Order.symm h

theorem trans (h : Proof Γ (.eq s t)) (k : Proof Γ (.eq t u)) :
    Proof Γ (.eq s u) := Order.trans h k

theorem ltCong (h : Proof Γ (.eq s t)) (k : Proof Γ (.eq u v))
    (d : Proof Γ (.lt s u)) : Proof Γ (.lt t v) := by
  have e := Proof.replace (.lt (.var 0) u.lift) h
  have f := Proof.replace (.lt t.lift (.var 0)) k
  simp only [Form.inst, Form.sub, Term.sub, lift_plug, Sub.plug, Fin.cases_zero] at e f
  exact f (e d)

theorem addCong (h : Proof Γ (.eq s t)) (k : Proof Γ (.eq u v)) :
    Proof Γ (.eq (.add s u) (.add t v)) := by
  have e := Proof.replace (.eq (Term.add s u).lift (.add (.var 0) u.lift)) h
  simp only [Form.inst, Form.sub, Term.sub, lift_plug, Sub.plug, Fin.cases_zero] at e
  exact trans (e (.refl _)) (Order.congrAdd t k)

theorem mulCong (h : Proof Γ (.eq s t)) (k : Proof Γ (.eq u v)) :
    Proof Γ (.eq (.mul s u) (.mul t v)) := by
  have e := Proof.replace (.eq (Term.mul s u).lift (.mul (.var 0) u.lift)) h
  have f := Proof.replace (.eq (Term.mul s u).lift (.mul t.lift (.var 0))) k
  simp only [Form.inst, Form.sub, Term.sub, lift_plug, Sub.plug, Fin.cases_zero] at e f
  exact f (e (.refl _))

theorem powCong (h : Proof Γ (.eq s t)) (k : Proof Γ (.eq u v)) :
    Proof Γ (.eq (.pow s u) (.pow t v)) := by
  have e := Proof.replace (.eq (Term.pow s u).lift (.pow (.var 0) u.lift)) h
  have f := Proof.replace (.eq (Term.pow s u).lift (.pow t.lift (.var 0))) k
  simp only [Form.inst, Form.sub, Term.sub, lift_plug, Sub.plug, Fin.cases_zero] at e f
  exact f (e (.refl _))

theorem addNum (x y : Nat) : Proof Γ (.eq (.add (.num x) (.num y)) (.num (x+y))) := by
  induction y with
  | zero => exact .base (.add0 _)
  | succ y ih =>
    exact trans (Order.congrAdd _ (.base (.numeral y)))
      (trans (.base (.addS _ _))
        (trans (Order.congrS ih) (symm (.base (.numeral (x+y))))))

theorem mulNum (x y : Nat) : Proof Γ (.eq (.mul (.num x) (.num y)) (.num (x*y))) := by
  induction y with
  | zero => exact .base (.mul0 _)
  | succ y ih =>
    rw [Nat.mul_succ]
    exact trans (mulCong (.refl _) (.base (.numeral y)))
      (trans (.base (.mulS _ _)) (trans (addCong ih (.refl _)) (addNum _ _)))

theorem powNum (x y : Nat) : Proof Γ (.eq (.pow (.num x) (.num y)) (.num (x^y))) := by
  induction y with
  | zero => exact .base (.pow0 _)
  | succ y ih =>
    rw [Nat.pow_succ]
    exact trans (powCong (.refl _) (.base (.numeral y)))
      (trans (.base (.powS _ _)) (trans (mulCong ih (.refl _)) (mulNum _ _)))

theorem norm (a : Term 0) {Γ : Context 0} :
    Proof Γ (.eq a (.num (a.eval empty))) := by
  induction a with
  | var i => exact Fin.elim0 i
  | num i => exact .refl _
  | add _ _ h k => exact trans (addCong h k) (addNum _ _)
  | mul _ _ h k => exact trans (mulCong h k) (mulNum _ _)
  | pow _ _ h k => exact trans (powCong h k) (powNum _ _)

theorem neNum {x y : Nat} (h : x ≠ y) : Proof Γ (.neg (.eq (.num x) (.num y))) := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => exact False.elim (h rfl)
    | succ y =>
      exact .negI (trans (symm (.base (.numeral y))) (symm (.here _ _))) (.base (.nz _))
  | succ x ih =>
    cases y with
    | zero =>
      exact .negI (trans (symm (.base (.numeral x))) (.here _ _)) (.base (.nz _))
    | succ y =>
      apply Proof.negI _ ((ih (show x ≠ y by omega)).more _)
      exact .mp (.base (.inj _ _))
        (trans (symm (.base (.numeral x))) (trans (.here _ _) (.base (.numeral y))))

theorem ltNum {x y : Nat} (h : x < y) : Proof Γ (.lt (.num x) (.num y)) := by
  induction y with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ y ih =>
    apply ltCong (.refl _) (symm (.base (.numeral y)))
    by_cases e : x = y
    · subst y; exact ltSelf _
    · exact ltStep (ih (by omega))

theorem nltNum {x y : Nat} (h : ¬ x < y) : Proof Γ (.neg (.lt (.num x) (.num y))) := by
  induction y with
  | zero => exact ltZ _
  | succ y ih =>
    apply Proof.negI _ ((ih (by omega)).more _)
    apply ltSplit (ltCong (.refl _) (.base (.numeral y)) (Proof.here _ Γ))
    · exact .here _ _
    · have e : x ≠ y := by omega
      exact Order.absurd (.here _ _) (neNum e)

end LTF.A.Outer
