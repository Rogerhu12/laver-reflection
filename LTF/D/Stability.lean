import LTF.D.Divisibility

/-! Exact preservation of an unsaturated valuation under a change
of modulus. This handles the arithmetic part of table projection. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var add mul)

variable {n : Nat} {Γ : Context n}

theorem powerTransfer (s y z u w : Term n) (h : Proof Γ (.eq s (add y w))) :
    Proof Γ (.iff (dividesF (two y) z) (dividesF (two y) (add z (mul (two s) u)))) := by
  have e := addL z (mulR u (tr (twoEq h) (twoSum y w)))
  have p : Proof Γ (.iff (dividesF (two y) z)
      (dividesF (two y) (add z (mul (mul (two y) (two w)) u)))) :=
    preserveDivisibility _ _ _ _
  exact .pair (.intro (divCongr (sym (e.more _)) ((p.fst.more _).mp (.here _ _))))
    (.intro ((p.snd.more _).mp (divCongr (e.more _) (.here _ _))))

theorem valueTransfer (s S y z u w : Term n) (h : Proof Γ (.eq s (add y (Laver.Arith.next w))))
    (hs : Proof Γ (.lt s S)) (v : Proof Γ (valueF s y z)) :
    Proof Γ (valueF S y (add z (mul (two s) u))) := by
  have lo := (powerTransfer s y z u (Laver.Arith.next w) h).fst.mp v.snd.fst
  have e := tr h (tr (.base (.addS y w)) (sym (succAdd y w)))
  have hi := (powerTransfer s (Laver.Arith.next y) z u w e).snd
  exact .pair (ltTrans v.fst hs) (.pair lo
    (.negI ((hi.more _).mp (.here _ _)) (v.snd.snd.more _)))

theorem liftValue (s y z : Term n) :
    (valueF s y z).lift = valueF s.lift y.lift z.lift := by
  simp only [valueF, Form.and, Form.lift, Form.sub, shiftEq, dividesF, Form.ex, Term.sub,
    upTerm, two, Laver.Arith.next, Term.lift] <;> rfl

theorem valuationStable (s S y z u : Term n) :
    Proof [] (.imp (.lt s S) (.imp (valueF s y z) (valueF S y (add z (mul (two s) u))))) := by
  apply Proof.intro
  apply Proof.intro
  have h := Proof.here (valueF s y z) [Form.lt s S]
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef y s))) h.fst) ?_
  rw [liftValue]
  have hv : Proof (raiseCtx [valueF s y z, .lt s S]) (valueF s y z).lift := .here _ _
  rw [liftValue] at hv
  have hs : Proof (raiseCtx [valueF s y z, .lt s S]) (Form.lt s S).lift :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Form.lift, Form.sub, shiftEq] at hs
  exact valueTransfer s.lift S.lift y.lift z.lift u.lift (var 0)
    (.here _ _) (hs.more _) (hv.more _)

def stabilitySentence : Form 0 :=
  close (.imp (.lt (var 4) (var 3))
    (.imp (valueF (var 4) (var 2) (var 1))
      (valueF (var 3) (var 2) (add (var 1) (mul (two (var 4)) (var 0))))) : Form 5)

theorem stabilityProof : PA stabilitySentence :=
  closeProof (n := 5) (valuationStable (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal
