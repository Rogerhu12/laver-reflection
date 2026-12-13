import LTF.D.Distrib
import LTF.D.Image

/-! Transport left distributivity through the injective representative map.
Each of the eight representatives is chosen inside PA. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
variable {n : Nat} {Γ : Context n} {h M a b c x y z w q : Term n}

def square (h M a b c x y z w q : Term n) : Form n :=
  .and (.and (valid (add h h) M) (.lt (num 1) h))
    (.and (.and (.and (.lt a h) (.lt b h)) (.and (.lt c h) (.lt x h)))
      (.and (.and (.and (.lt y h) (.lt z h)) (.and (.lt w h) (.lt q h)))
        (.and (image h M b c x) (.and (image h M a b y) (.and (image h M a c z)
          (.and (image h M a x w) (image h M y z q)))))))

theorem squareLift (r : Proof Γ (square h M a b c x y z w q)) (p : Form (n+1)) :
    Proof (p :: raiseCtx Γ) (square h.lift M.lift a.lift b.lift c.lift x.lift
      y.lift z.lift w.lift q.lift) := by
  have k := shiftProof r
  simp only [square, Form.lift, Form.and, Form.sub, imageSub, validSub, Term.sub, shiftEq] at k
  exact k.more p

theorem fromSquare {A B D X Y Z W Q : Term n}
    (r : Proof Γ (square h M a b c x y z w q))
    (l : Proof Γ (upper h a A)) (m : Proof Γ (upper h b B)) (o : Proof Γ (upper h c D))
    (i : Proof Γ (upper h x X)) (j : Proof Γ (upper h y Y)) (k : Proof Γ (upper h z Z))
    (u : Proof Γ (upper h w W)) (v : Proof Γ (upper h q Q)) :
    Proof Γ (.eq w q) := by
  have t := r.snd.snd.snd
  have e := distribEq r.fst.fst l.snd.fst m.snd.fst o.snd.fst
    (imageRead t.fst m o i) (imageRead t.snd.fst l m j)
    (imageRead t.snd.snd.fst l o k) (imageRead t.snd.snd.snd.fst l i u)
    (imageRead t.snd.snd.snd.snd j k v)
  exact upperInjective (upperChange u e) v

private theorem carryUpper {X : Term n} (p : Form (n+1)) (r : Proof Γ (upper h x X)) :
    Proof (p :: raiseCtx Γ) (upper h.lift x.lift X.lift) :=
  (raiseUpper r).more p

private theorem chooseUpper {i j : Term n} (hh : Proof Γ (.lt (num 1) h))
    (b : Proof Γ (.lt x h))
    (k : Proof (upper h.lift x.lift (var 0) :: raiseCtx Γ) (.eq i.lift j.lift)) :
    Proof Γ (.eq i j) := by
  apply Proof.exE (upperTotal hh b)
  simp only [Form.lift, Form.sub, shiftEq]
  exact k

theorem squareEq (r : Proof Γ (square h M a b c x y z w q)) :
    Proof Γ (.eq w q) := by
  apply chooseUpper r.fst.snd r.snd.fst.fst.fst
  let p1 := upper h.lift a.lift (var 0)
  have r1 := squareLift r p1
  apply chooseUpper r1.fst.snd r1.snd.fst.fst.snd
  let p2 := upper h.lift.lift b.lift.lift (var 0)
  have r2 := squareLift r1 p2
  apply chooseUpper r2.fst.snd r2.snd.fst.snd.fst
  let p3 := upper h.lift.lift.lift c.lift.lift.lift (var 0)
  have r3 := squareLift r2 p3
  apply chooseUpper r3.fst.snd r3.snd.fst.snd.snd
  let p4 := upper h.lift.lift.lift.lift x.lift.lift.lift.lift (var 0)
  have r4 := squareLift r3 p4
  apply chooseUpper r4.fst.snd r4.snd.snd.fst.fst.fst
  let p5 := upper h.lift.lift.lift.lift.lift y.lift.lift.lift.lift.lift (var 0)
  have r5 := squareLift r4 p5
  apply chooseUpper r5.fst.snd r5.snd.snd.fst.fst.snd
  let p6 := upper h.lift.lift.lift.lift.lift.lift z.lift.lift.lift.lift.lift.lift (var 0)
  have r6 := squareLift r5 p6
  apply chooseUpper r6.fst.snd r6.snd.snd.fst.snd.fst
  let p7 := upper h.lift.lift.lift.lift.lift.lift.lift w.lift.lift.lift.lift.lift.lift.lift (var 0)
  have r7 := squareLift r6 p7
  apply chooseUpper r7.fst.snd r7.snd.snd.fst.snd.snd
  let p8 := upper h.lift.lift.lift.lift.lift.lift.lift.lift q.lift.lift.lift.lift.lift.lift.lift.lift (var 0)
  have r8 := squareLift r7 p8
  exact fromSquare r8
    (carryUpper p8 (carryUpper p7 (carryUpper p6 (carryUpper p5 (carryUpper p4 (carryUpper p3 (carryUpper p2 (Proof.here p1 _))))))))
    (carryUpper p8 (carryUpper p7 (carryUpper p6 (carryUpper p5 (carryUpper p4 (carryUpper p3 (Proof.here p2 _)))))))
    (carryUpper p8 (carryUpper p7 (carryUpper p6 (carryUpper p5 (carryUpper p4 (Proof.here p3 _))))))
    (carryUpper p8 (carryUpper p7 (carryUpper p6 (carryUpper p5 (Proof.here p4 _)))))
    (carryUpper p8 (carryUpper p7 (carryUpper p6 (Proof.here p5 _))))
    (carryUpper p8 (carryUpper p7 (Proof.here p6 _)))
    (carryUpper p8 (Proof.here p7 _))
    (Proof.here p8 _)

end LTF.D.Internal.Step
