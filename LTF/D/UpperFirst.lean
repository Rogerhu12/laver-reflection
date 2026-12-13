import LTF.D.Image
import LTF.D.Midpoint

/-! The inherited first-column law. In a positive upper row the midpoint
is a zero, so column h+1 has the value in column 1. Row zero instead uses
the identity law, which also fixes the upper representative of 1. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal.Block (afterAdd ltAddL)

variable {n : Nat} {Γ : Context n} {h t M a A X d D : Term n}

private theorem sizeValid (f : Proof Γ (valid d M)) (e : Proof Γ (.eq d D)) :
    Proof Γ (valid D M) := by
  have r := Proof.replace (valid (var 0) M.lift) e
  simp only [Form.inst, validSub, Term.sub, unplug] at r
  exact r f

theorem midpointDouble (f : Proof Γ (active (add h h) M A))
    (mid : Proof Γ (.eq (add h h) (two t))) (pos : Proof Γ (.lt (num 0) A)) :
    Proof Γ (C (add h h) M A h (num 0)) := by
  have g : Proof Γ (active (two t) M A) :=
    .pair (sizeValid f.fst mid) (.pair (rightLt f.snd.fst mid) (rightLt f.snd.snd mid))
  have k := midpointOfSize g pos mid
  have r := Proof.replace (C (var 0) M.lift A.lift h.lift (num 0)) (sym mid)
  simp only [Form.inst, entrySub, Term.sub, unplug] at r
  exact r k

private theorem bigModulus (hh : Proof Γ (.lt (num 1) h)) :
    Proof Γ (.lt (num 1) (add h h)) :=
  ltTrans hh (afterAdd h (zeroInside hh))

private theorem representOne (hh : Proof Γ (.lt (num 1) h)) :
    Proof Γ (upper h (num 1) (add h (num 1))) :=
  upperPos (rightLt (selfNext (num 0)) (sym (.base (.numeral 0)))) hh

private theorem shiftedFirst (f : Proof Γ (valid (add h h) M))
    (hh : Proof Γ (.lt (num 1) h)) (mid : Proof Γ (.eq (add h h) (two t)))
    (ha : Proof Γ (.lt a h)) (pos : Proof Γ (.lt (num 0) a))
    (c : Proof Γ (C (add h h) M (add h a) (num 1) X)) :
    Proof Γ (C (add h h) M (add h a) (add h (num 1)) X) := by
  have g : Proof Γ (active (add h h) M (add h a)) :=
    .pair f (.pair (bigModulus hh) (ltAddL h ha))
  have z := midpointDouble g mid (ltTrans (zeroInside hh) (afterAdd h pos))
  exact shiftValue g z (ltAddL h hh) c

private theorem upperOrdinary (f : Proof Γ (valid (add h h) M))
    (hh : Proof Γ (.lt (num 1) h)) (mid : Proof Γ (.eq (add h h) (two t)))
    (ha : Proof Γ (.lt a h)) (b : Proof Γ (.lt (Laver.Arith.next a) h))
    (pos : Proof Γ (.lt (num 0) a)) :
    Proof Γ (image h M a (num 1) (Laver.Arith.next a)) := by
  have e := sym (Proof.base (Γ := Γ) (.addS h a))
  have bound := leftLt e (ltAddL h b)
  have c := (firstAt (add h h) M (add h a) f (ltAddL h ha)).fst.mp bound
  exact imageIntro (upperPos pos ha) (representOne hh) (upperPos (positiveSucc a) b)
    (shiftedFirst f hh mid ha pos (moveEntry c e))

private theorem upperIdentity (f : Proof Γ (valid (add h h) M))
    (hh : Proof Γ (.lt (num 1) h)) (z : Proof Γ (.eq a (num 0))) :
    Proof Γ (image h M a (num 1) (Laver.Arith.next a)) := by
  have e := tr (Proof.base (Γ := Γ) (.numeral 0)) (sym (addR (num 1) z))
  have r := representOne hh
  exact imageIntro (upperReindex (upperZero hh) (sym z)) r (upperReindex r e)
    (identityEntry f (bigModulus hh) r.snd.fst)

theorem upperFirst (f : Proof Γ (valid (add h h) M))
    (hh : Proof Γ (.lt (num 1) h)) (mid : Proof Γ (.eq (add h h) (two t)))
    (ha : Proof Γ (.lt a h)) (b : Proof Γ (.lt (Laver.Arith.next a) h)) :
    Proof Γ (image h M a (num 1) (Laver.Arith.next a)) := by
  apply upperCases a
  · exact upperOrdinary (f.more _) (hh.more _) (mid.more _) (ha.more _) (b.more _) (.here _ _)
  · exact upperIdentity (f.more _) (hh.more _) (.here _ _)

theorem upperWrap (f : Proof Γ (valid (add h h) M))
    (hh : Proof Γ (.lt (num 1) h)) (mid : Proof Γ (.eq (add h h) (two t)))
    (ha : Proof Γ (.lt a h)) (b : Proof Γ (.eq (Laver.Arith.next a) h)) :
    Proof Γ (image h M a (num 1) (num 0)) := by
  have pos : Proof Γ (.lt (num 0) a) :=
    (cancelSuccLt (num 0) a).closed.mp (leftLt (sym (.base (.numeral 0))) (rightLt hh (sym b)))
  have e := tr (sym (.base (.addS h a))) (addL h b)
  have c := (firstAt (add h h) M (add h a) f (ltAddL h ha)).snd.mp e
  exact imageIntro (upperPos pos ha) (representOne hh) (upperZero hh)
    (shiftedFirst f hh mid ha pos c)

end LTF.D.Internal.Step
