import LTF.D.Uniform

/-! PA identities for changing the table modulus. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (num var add mul)
variable {n : Nat} {Γ : Context n} {a b : Term n}

theorem mulR (z : Term n) (h : Proof Γ (.eq a b)) :
    Proof Γ (.eq (mul a z) (mul b z)) := by
  have k := Proof.replace (.eq (mul a.lift z.lift) (mul (var 0) z.lift)) h
  simp only [Form.inst, Form.sub, Term.sub, unplug] at k
  exact k (.refl _)

theorem addSwap (x y : Term n) : Proof Γ (.eq (add x y) (add y x)) := by
  let p : Form (n+1) := .eq (add x.lift (var 0)) (add (var 0) x.lift)
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug]
      exact tr (.base (.add0 x)) (sym (zeroPlus x))
    · have ih := Proof.here p []
      simp only [p, Form.sub, Term.sub, skeep]
      exact tr (.base (.addS x.lift (var 0)))
        (tr (addR (num 1) ih) (sym (succAdd (var 0) x.lift)))
  have k := h.spec y
  simp only [p, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k.closed

theorem cancelSum (x y z : Term n) :
    Proof Γ (.imp (.eq (add x z) (add y z)) (.eq x y)) := by
  let p : Form (n+1) := .imp (.eq (add x.lift (var 0)) (add y.lift (var 0))) (.eq x.lift y.lift)
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug]
      exact .intro (tr (sym (.base (.add0 x))) (tr (.here _ _) (.base (.add0 y))))
    · have ih := Proof.here p []
      simp only [p, Form.sub, Term.sub, skeep]
      apply Proof.intro
      apply Proof.mp (ih.more _)
      apply Proof.mp (Proof.base (.inj (add x.lift (var 0)) (add y.lift (var 0))))
      exact tr (sym (.base (.addS x.lift (var 0)))) (tr (.here _ _) (.base (.addS y.lift (var 0))))
  have k := h.spec z
  simp only [p, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k.closed

theorem mulAdd (x y z : Term n) :
    Proof Γ (.eq (mul x (add y z)) (add (mul x y) (mul x z))) := by
  let p : Form (n+1) := .eq (mul x.lift (add y.lift (var 0)))
    (add (mul x.lift y.lift) (mul x.lift (var 0)))
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug]
      exact tr (mulL x (.base (.add0 y)))
        (sym (tr (addL (mul x y) (.base (.mul0 x))) (.base (.add0 _))))
    · have ih := Proof.here p []
      simp only [p, Form.sub, Term.sub, skeep]
      exact tr (mulL x.lift (.base (.addS y.lift (var 0))))
        (tr (.base (.mulS x.lift (add y.lift (var 0))))
          (tr (addR x.lift ih) (tr (assoc (mul x.lift y.lift) (mul x.lift (var 0)) x.lift)
            (sym (addL _ (.base (.mulS x.lift (var 0))))))))
  have k := h.spec z
  simp only [p, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k.closed

theorem mulAssoc (x y z : Term n) :
    Proof Γ (.eq (mul (mul x y) z) (mul x (mul y z))) := by
  let p : Form (n+1) := .eq (mul (mul x.lift y.lift) (var 0))
    (mul x.lift (mul y.lift (var 0)))
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug]
      exact tr (.base (.mul0 _)) (sym (tr (mulL x (.base (.mul0 y))) (.base (.mul0 x))))
    · have ih := Proof.here p []
      simp only [p, Form.sub, Term.sub, skeep]
      exact tr (.base (.mulS (mul x.lift y.lift) (var 0)))
        (tr (addR (mul x.lift y.lift) ih)
          (sym (tr (mulL x.lift (.base (.mulS y.lift (var 0))))
            (mulAdd x.lift (mul y.lift (var 0)) y.lift))))
  have k := h.spec z
  simp only [p, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k.closed

theorem mulOneRight (x : Term n) : Proof Γ (.eq (mul x (num 1)) x) :=
  tr (mulL x (.base (.numeral 0))) (tr (.base (.mulS x (num 0)))
    (tr (addR x (.base (.mul0 x))) (zeroPlus x)))

theorem twoSum (x y : Term n) :
    Proof Γ (.eq (two (add x y)) (mul (two x) (two y))) := by
  let p : Form (n+1) := .eq (two (add x.lift (var 0))) (mul (two x.lift) (two (var 0)))
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, two, unplug]
      exact tr (twoEq (.base (.add0 x)))
        (sym (tr (mulL (two x) (.base (.pow0 (num 2)))) (mulOneRight _)))
    · have ih := Proof.here p []
      simp only [p, Form.sub, Term.sub, two, skeep]
      exact tr (twoEq (.base (.addS x.lift (var 0))))
        (tr (.base (.powS (num 2) (add x.lift (var 0))))
          (tr (mulR (num 2) ih)
            (tr (mulAssoc (two x.lift) (two (var 0)) (num 2))
              (sym (mulL (two x.lift) (.base (.powS (num 2) (var 0))))))))
  have k := h.spec y
  simp only [p, Form.inst, Form.sub, Term.sub, two, unplug] at k
  exact k.closed

end LTF.D.Internal
