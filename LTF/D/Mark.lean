import LTF.D.EdgeRead

/-! Specialize the full H+1 coordinate transport at the mark, and
retain the required prefix for the second source column. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Block

variable {n m : Nat} {Γ : Context n} {s H M U V P a b i x y : Term n}

theorem actionLift (s M P a b : Term n) :
    (actionF s M P a b).lift = actionF s.lift M.lift P.lift a.lift b.lift := by
  simp only [Form.lift, actionSub, shiftEq]

theorem actCongr (r : Proof Γ (actionF s M P a b))
    (l : Proof Γ (.eq a x)) (t : Proof Γ (.eq b y)) : Proof Γ (actionF s M P x y) := by
  have k := Proof.replace (actionF s.lift M.lift P.lift (var 0) b.lift) l
  have h := Proof.replace (actionF s.lift M.lift P.lift x.lift (var 0)) t
  simp only [Form.inst, actionSub, Term.sub, unplug] at k h
  exact h (k r)

theorem hitSub (s M P U V i : Term n) (σ : Laver.Arith.Sub n m) :
    (hitF s M P U V i).sub σ =
      hitF (s.sub σ) (M.sub σ) (P.sub σ) (U.sub σ) (V.sub σ) (i.sub σ) := by
  simp only [hitF, Form.ex, Form.and, Form.sub, readSub, actionSub, Term.sub, upTerm] <;> rfl

theorem atMark (h : Proof Γ (hitF s M P U V i))
    (l : Proof Γ (readF s U i a)) (r : Proof Γ (readF s V i b)) :
    Proof Γ (actionF s M P a b) := by
  let q := Form.and (readF s.lift.lift U.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift V.lift.lift i.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift P.lift.lift (var 1) (var 0)))
  let p := Form.ex q
  apply Proof.exE (p := p) h
  rw [actionLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [actionLift]
  have k := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have e := functionalRead _ _ _ _ _ k.fst ((shiftRead ((shiftRead l).more p)).more q)
  have f := functionalRead _ _ _ _ _ k.snd.fst ((shiftRead ((shiftRead r).more p)).more q)
  exact actCongr k.snd.snd e f

def transport (H s M P U V : Term n) :=
  below (Laver.Arith.next H) (hitF s.lift M.lift P.lift U.lift V.lift (var 0))

theorem transportAt (h : Proof Γ (transport H s M P U V))
    (hi : Proof Γ (.lt i (Laver.Arith.next H))) (l : Proof Γ (readF s U i a))
    (r : Proof Γ (readF s V i b)) : Proof Γ (actionF s M P a b) := by
  have k := specializeBelow h hi
  simp only [Form.inst, hitSub, Term.sub, unplug] at k
  exact atMark k l r

def fullJump (w : Window n) (L R : Term n) : Form n :=
  .and (.lt w.P (two w.s)) (.and (fixesF w.s w.M w.P w.left.p)
    (.and (transport w.H w.s w.M w.P L R)
      (transport w.H w.s w.M w.P w.left.U w.right.U)))

theorem jump (w : Window n) (L R : Term n) (h : Proof Γ (fullJump w L R))
    (l : Proof Γ (readF w.s L (num 0) w.left.p))
    (r : Proof Γ (readF w.s R (num 0) w.right.p)) : Proof Γ w.jump := by
  have hi : Proof Γ (.lt (num 0) (Laver.Arith.next w.H)) :=
    ltOfNotGt (selfNext _) (.negI ((cancelSuccLt _ _).closed.mp (.here _ _)) (notLtZero _))
  have p := transportAt h.snd.snd.fst hi l r
  have v := (shorten w.H (Laver.Arith.next w.H) w.moveBody).closed.mp (noReverse (selfNext w.H) (Γ := Γ))
  exact .pair h.fst (.pair h.snd.fst (.pair p (v.mp h.snd.snd.snd)))

end LTF.D.Internal.Coordinates
