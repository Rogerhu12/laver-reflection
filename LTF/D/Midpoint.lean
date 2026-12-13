import LTF.D.ZeroAdvance
import LTF.D.EarlyZero

/-! In every valid table of size 2^(x+1) the column 2^x has value
zero in every nonzero row. The induction on the divisibility exponent
is an instance of the object induction axiom. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
variable {n : Nat} {Γ : Context n} {d M a s h : Term n}

theorem firstZero (f : Proof Γ (active d M a)) (ha : Proof Γ (.lt (num 0) a)) :
    Proof Γ (hasZero d M a (num 0)) := by
  let p := Form.and (.lt (num 0) (var 0)) (.and (.lt (var 0) d.lift)
    (C d.lift M.lift a.lift (var 0) (num 0)))
  apply Proof.exE (p := p) (earlyZero f ha)
  rw [hasZeroLift]
  have k := Proof.here p (raiseCtx Γ)
  exact chooseZero (p := var 0)
    (.pair k.fst (.pair k.snd.fst (.pair k.snd.snd (unitDivisor _))))

def zeroByPower (s M a : Term n) : Form (n+1) :=
  hasZero (two s.lift) M.lift a.lift (var 0)

theorem powerAt (s M a t : Term n) :
    (zeroByPower s M a).inst t = hasZero (two s) M a t := by
  simp only [zeroByPower, Form.inst, hasZeroSub, two, Term.sub, unplug] <;> rfl

theorem propagateZero (f : Proof Γ (active (two s) M a))
    (dd : Proof Γ (.eq (add h h) (two s))) (miss : Proof Γ (.neg (C (two s) M a h (num 0)))) :
    Proof Γ (stays s (zeroByPower s M a)) := by
  let b := Form.lt (var 0) s.lift
  let p := zeroByPower s M a
  have v := Projection.powerDvd (Proof.here b (raiseCtx Γ))
  have w := advanceZero (t := var 0) (((shiftActive f).more b).more p)
    (((shiftEqual dd).more b).more p) (((raiseMiss miss).more b).more p)
    (v.more p) (Proof.here p _)
  apply Proof.gen
  apply Proof.intro
  apply Proof.intro
  simp only [zeroByPower, hasZeroSub, Term.sub, two, skeep]
  exact w

theorem midpointOfSize (f : Proof Γ (active (two s) M a))
    (ha : Proof Γ (.lt (num 0) a)) (dd : Proof Γ (.eq (add h h) (two s))) :
    Proof Γ (C (two s) M a h (num 0)) := by
  let miss := Form.neg (C (two s) M a h (num 0))
  have r := propagate s (zeroByPower s M a)
  rw [powerAt, powerAt] at r
  have k := r.closed.mp (firstZero f ha)
  have u := propagateZero (f.more miss) (dd.more miss) (Proof.here miss Γ)
  exact .reductio ((k.more miss).mp u) (impossibleZero s M a)

theorem midpointZero (x : Term n)
    (f : Proof Γ (active (two (Laver.Arith.next x)) M a))
    (ha : Proof Γ (.lt (num 0) a)) :
    Proof Γ (C (two (Laver.Arith.next x)) M a (two x) (num 0)) :=
  midpointOfSize f ha (twicePow x)

def middleRule (x M a : Term n) : Form n :=
  .imp (active (two (Laver.Arith.next x)) M a) (.imp (.lt (num 0) a)
    (C (two (Laver.Arith.next x)) M a (two x) (num 0)))

theorem middleOpen (x M a : Term n) : Proof [] (middleRule x M a) :=
  .intro (.intro (midpointZero x
    ((Proof.here (active (two (Laver.Arith.next x)) M a) []).more (.lt (num 0) a))
    (.here _ _)))

def middleSentence : Form 0 :=
  close (middleRule (var 2) (var 1) (var 0) : Form 3)

theorem middleProof : PA middleSentence :=
  closeProof (n := 3) (middleOpen (var 2) (var 1) (var 0))

end LTF.D.Internal.Step
