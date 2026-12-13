import LTF.D.Append

/-! The address b + h*a and its inverse within a square table.
The row search uses the change from h*a ≤ i to i < h*(a+1). -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Block (ltAddL ltAddR noShrink divisionSub)

variable {n m : Nat} {Γ : Context n} {h i a b A B : Term n}

theorem rowBound (hb : Proof Γ (.lt b h)) (ha : Proof Γ (.lt a h)) :
    Proof Γ (.lt (add b (mul h a)) (mul h h)) := by
  have e : Proof Γ (.eq (add h (mul h a)) (mul h (Laver.Arith.next a))) :=
    tr (addSwap h (mul h a)) (sym (.base (.mulS h a)))
  have le := noShrink h ((gapOfNot (Laver.Arith.next a) h).closed.mp (noReverseSucc ha))
  exact ltOfNotGt (rightLt (ltAddR (mul h a) hb) e) le

theorem rowUnique (hb : Proof Γ (.lt b h)) (hB : Proof Γ (.lt B h))
    (e : Proof Γ (.eq (add b (mul h a)) (add B (mul h A)))) :
    Proof Γ (.and (.eq b B) (.eq a A)) := by
  have k := divisionUnique h b B a A hb hB e
  exact .pair k.snd k.fst

/-- The outer witness is the row a, the inner one is the column b. -/
def rowPlace (h i : Term n) : Form n :=
  .ex (.and (.lt (var 0) h.lift) (divisionF h.lift i.lift (var 0)))

theorem rowPlaceSub (h i : Term n) (σ : Laver.Arith.Sub n m) :
    (rowPlace h i).sub σ = rowPlace (h.sub σ) (i.sub σ) := by
  simp only [rowPlace, Form.ex, Form.and, Form.sub, divisionSub, Term.sub, upTerm] <;> rfl

private theorem dropLeft {x : Term n} (lt : Proof Γ (.lt (add x a) (add x b))) :
    Proof Γ (.lt a b) := by
  have k : Proof Γ (.neg (.lt b a)) :=
    .negI (ltAddL x (.here _ _)) ((noReverse lt).more _)
  let r := Form.neg (.lt a b)
  have e := antisymmGap a b (Proof.here r Γ) (k.more r)
  exact .reductio (rightLt (lt.more r) (sym (addL x e))) (noSelf (add x a))

private theorem rowRemainder (lo : Proof Γ (.neg (.lt i (mul h a))))
    (hi : Proof Γ (.lt i (mul h (Laver.Arith.next a)))) :
    Proof Γ (divisionF h i a) := by
  have gap := (gapOfNot (mul h a) i).closed.mp lo
  have u := rightLt hi (.base (.mulS h a))
  apply Proof.exE gap
  let p := Form.eq i.lift (add (mul h.lift a.lift) (var 0))
  have k := Proof.here p (raiseCtx Γ)
  have t := leftLt (sym k) ((shiftLess u).more p)
  exact repack (.pair (dropLeft (x := mul h.lift a.lift) t)
    (tr k (addSwap (mul h.lift a.lift) (var 0))))

theorem coverRect {D : Term n} (hi : Proof Γ (.lt i (mul h D))) :
    Proof Γ (.ex (.and (.lt (var 0) D.lift) (divisionF h.lift i.lift (var 0)))) := by
  let r : Form (n+1) := .neg (.lt i.lift (mul h.lift (var 0)))
  have k := boundary D r
  simp only [r, Form.inst, Form.sub, Term.sub, unplug] at k
  have start : Proof Γ (.neg (.lt i (mul h (num 0)))) :=
    .negI (rightLt (.here _ _) (.base (.mul0 h))) (notLtZero i)
  have stop : Proof Γ (.neg (.neg (.lt i (mul h D)))) :=
    .negI (hi.more _) (.here _ _)
  have g := (k.closed.mp start).mp stop
  let p := changeAt D r
  apply Proof.exE (p := p) g
  have w := Proof.here p (raiseCtx Γ)
  have endAt : Proof (p :: raiseCtx Γ) (.lt i.lift (mul h.lift (Laver.Arith.next (var 0)))) := by
    have d := doubleNeg w.snd.snd
    simp only [Form.sub, Term.sub, skeep] at d
    exact d
  exact repack (.pair w.fst (rowRemainder w.snd.fst endAt))

theorem rowCover (hi : Proof Γ (.lt i (mul h h))) : Proof Γ (rowPlace h i) :=
  coverRect hi

end LTF.D.Internal.Step
