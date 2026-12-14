import LTF.D.MinZero
import LTF.D.ZeroMultiples
import LTF.D.Complement
import LTF.D.ZeroArithmetic

/-! In PA the first positive zero divides the modulus. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)

variable {n : Nat} {Γ : Context n} {d M a p q : Term n}

theorem leastDividesOfSum (f : Proof Γ (active d M a))
    (m : Proof Γ (leastZero d M a p)) (hq : Proof Γ (.lt (num 0) q))
    (sum : Proof Γ (.eq (add p q) d)) : Proof Γ (dividesF p d) := by
  have b := complementBound m.fst sum
  have z := complementZero f m.fst hq sum m.snd.snd.fst
  have v := dividesOfZero f m.fst m.snd.fst m.snd.snd.fst m.snd.snd.snd b z
  have w := (pushMultiple p q (num 1)).closed.mp v
  exact divCongr (tr (addL q (mulOneRight p)) (tr (addSwap q p) sum)) w

theorem leastDivides (f : Proof Γ (active d M a)) (m : Proof Γ (leastZero d M a p)) :
    Proof Γ (dividesF p d) := by
  let r := Form.eq d.lift (add p.lift (Laver.Arith.next (var 0)))
  apply Proof.exE (p := r) ((Proof.base (.ldef p d)).fst.mp m.snd.fst)
  rw [divLift]
  have k := shiftProof m
  rw [leastZeroLift] at k
  exact leastDividesOfSum ((shiftActive f).more r) (k.more r) (positiveSucc (var 0))
    (sym (.here r _))

theorem leastPeriodSub {m : Nat} (d M a p : Term n) (σ : Laver.Arith.Sub n m) :
    (Form.and (leastZero d M a p) (dividesF p d)).sub σ =
      .and (leastZero (d.sub σ) (M.sub σ) (a.sub σ) (p.sub σ))
        (dividesF (p.sub σ) (d.sub σ)) := by
  simp only [Form.and, Form.sub, leastZeroSub, dividesF, Form.ex, Term.sub, upTerm] <;> rfl

def hasLeastPeriod (d M a : Term n) : Form n :=
  .ex (.and (leastZero d.lift M.lift a.lift (var 0)) (dividesF (var 0) d.lift))

theorem hasLeastPeriodLift (d M a : Term n) :
    (hasLeastPeriod d M a).lift = hasLeastPeriod d.lift M.lift a.lift := by
  simp only [hasLeastPeriod, Form.lift, Form.ex, Form.sub, leastPeriodSub, Term.sub,
    upTerm, shiftEq] <;> rfl

theorem leastPeriod (f : Proof Γ (active d M a)) (ha : Proof Γ (.lt (num 0) a)) :
    Proof Γ (hasLeastPeriod d M a) := by
  let r := leastZero d.lift M.lift a.lift (var 0)
  apply Proof.exE (p := r) (minZeroOfActive f ha)
  have k := Proof.here r (raiseCtx Γ)
  rw [hasLeastPeriodLift]
  apply Proof.exI (var 0)
  simp only [Form.inst, leastPeriodSub, Term.sub, unplug]
  exact .pair k (leastDivides ((shiftActive f).more r) k)

def leastPeriodSentence : Form 0 :=
  close (Form.imp (active (var 2) (var 1) (var 0)) (.imp (.lt (num 0) (var 0))
    (hasLeastPeriod (var 2) (var 1) (var 0))) : Form 3)

theorem leastPeriodProof : PA leastPeriodSentence := by
  let f := active (var 2 : Term 3) (var 1) (var 0)
  let a := Form.lt (num 0 : Term 3) (var 0)
  exact closeProof (n := 3) (.intro (.intro (leastPeriod ((Proof.here f []).more a) (.here a [f]))))

end LTF.D.Internal.Step
