import LTF.D.ZeroWitness
import LTF.D.Double
import LTF.D.Complement

/-! When the midpoint is not a zero, either the given interior zero
or its complement lies in the lower half. Doubling the smaller column
keeps it interior and raises the guaranteed power of two by one. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
variable {n : Nat} {Γ : Context n} {d M a h t p q : Term n}

theorem advanceSmall (f : Proof Γ (active d M a)) (dd : Proof Γ (.eq (add h h) d))
    (b : Proof Γ (.lt p h)) (hp : Proof Γ (.lt (num 0) p))
    (r : Proof Γ (C d M a p (num 0))) (v : Proof Γ (dividesF (two t) p)) :
    Proof Γ (hasZero d M a (Laver.Arith.next t)) := by
  have small := rightLt (doubleMono b) dd
  have u := doubleZero f hp small r v
  exact chooseZero (p := add p p) (.pair u.fst (.pair small u.snd))

theorem advanceByOther (f : Proof Γ (active d M a)) (dd : Proof Γ (.eq (add h h) d))
    (big : Proof Γ (.lt h p)) (r : Proof Γ (witnessAt d M a t p))
    (v : Proof Γ (dividesF (two t) d)) (e : Proof Γ (.eq (add p q) d))
    (pos : Proof Γ (.lt (num 0) q)) : Proof Γ (hasZero d M a (Laver.Arith.next t)) := by
  have z := complementZero f r.fst pos e r.snd.snd.fst
  have k := splitDivisor e r.snd.snd.snd v
  exact advanceSmall f dd (otherHalf dd big e) pos z k

theorem advanceLarge (f : Proof Γ (active d M a)) (dd : Proof Γ (.eq (add h h) d))
    (big : Proof Γ (.lt h p)) (r : Proof Γ (witnessAt d M a t p))
    (v : Proof Γ (dividesF (two t) d)) : Proof Γ (hasZero d M a (Laver.Arith.next t)) := by
  let e := Form.eq d.lift (add p.lift (Laver.Arith.next (var 0)))
  apply Proof.exE (p := e) ((Proof.base (.ldef p d)).fst.mp r.snd.fst)
  rw [hasZeroLift]
  exact advanceByOther (q := Laver.Arith.next (var 0))
    ((shiftActive f).more e) ((shiftEqual dd).more e) ((shiftLess big).more e)
    ((raiseAt r).more e) ((raiseDvd v).more e) (sym (.here _ _)) (positiveSucc _)

theorem advanceAt (f : Proof Γ (active d M a)) (dd : Proof Γ (.eq (add h h) d))
    (miss : Proof Γ (.neg (C d M a h (num 0)))) (v : Proof Γ (dividesF (two t) d))
    (r : Proof Γ (witnessAt d M a t p)) : Proof Γ (hasZero d M a (Laver.Arith.next t)) := by
  let b := Form.lt p h
  let k := Form.neg b
  have big : Proof (k :: Γ) (.lt h p) := by
    let u := Form.neg (.lt h p)
    have e := antisymmGap p h ((Proof.here k Γ).more u) (Proof.here u _)
    exact .reductio (moveColumn ((r.snd.snd.fst.more k).more u) e)
      ((miss.more k).more u)
  exact byCases b k _ (.intro (.here _ _))
    (.intro (advanceSmall (f.more b) (dd.more b) (.here _ _) (r.fst.more b)
      (r.snd.snd.fst.more b) (r.snd.snd.snd.more b)))
    (.intro (advanceLarge (f.more k) (dd.more k) big (r.more k) (v.more k)))

theorem raiseMiss (miss : Proof Γ (.neg (C d M a h (num 0)))) :
    Proof (raiseCtx Γ) (.neg (C d.lift M.lift a.lift h.lift (num 0))) := by
  have k := shiftProof miss
  simp only [Form.lift, Form.sub, entrySub, Term.sub, shiftEq] at k
  exact k

theorem advanceZero (f : Proof Γ (active d M a)) (dd : Proof Γ (.eq (add h h) d))
    (miss : Proof Γ (.neg (C d M a h (num 0)))) (v : Proof Γ (dividesF (two t) d))
    (r : Proof Γ (hasZero d M a t)) : Proof Γ (hasZero d M a (Laver.Arith.next t)) := by
  let z := witnessAt d.lift M.lift a.lift t.lift (var 0)
  apply Proof.exE (p := z) r
  rw [hasZeroLift]
  exact advanceAt (p := var 0) ((shiftActive f).more z) ((shiftEqual dd).more z)
    ((raiseMiss miss).more z) ((raiseDvd v).more z) (Proof.here z _)

end LTF.D.Internal.Step
