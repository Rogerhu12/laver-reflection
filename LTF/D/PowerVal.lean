import LTF.D.ActionCut

/-! Removing the odd factor of an integer when a common divisor also
divides a power of two. The induction runs inside the PA calculus. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (var num add mul)

variable {n m : Nat} {Γ : Context n} {p s x u v r k t z : Term n}

private theorem timesTwoSwap (v : Term n) :
    Proof Γ (.eq (mul v (num 2)) (mul (num 2) v)) := by
  let q : Form (n+1) := .eq (add (var 0) (var 0)) (mul (num 2) (var 0))
  have h : Proof [] (.all q) := by
    refine .mp (.mp (.base (.induction q)) ?_) (.gen (.intro ?_))
    · exact tr (.base (.add0 (num 0))) (sym (.base (.mul0 (num 2))))
    · let a : Term (n+1) := var 0
      have e : Proof [q] (.eq (add (Laver.Arith.next a) (Laver.Arith.next a))
          (add (add a a) (num 2))) :=
        tr (succAdd a (Laver.Arith.next a)) (tr (addR (num 1) (.base (.addS a a)))
          (tr (sym (.base (.addS (add a a) (num 1))))
            (addL (add a a) (sym (.base (.numeral 1))))))
      exact tr e (tr (addR (num 2) (Proof.here q [])) (sym (.base (.mulS (num 2) a))))
  exact tr (twice v) (h.spec v).closed

private theorem timesDvd (k : Term n) (d : Proof Γ (dividesF p z)) :
    Proof Γ (dividesF p (mul z k)) := by
  let a := Form.eq z.lift (mul p.lift (var 0))
  apply Proof.exE (p := a) d
  rw [divLift]
  exact divIntro (mul (var 0) k.lift)
    (tr (mulR k.lift (Proof.here a _)) (mulAssoc _ _ _))

private theorem stepProduct (d : Proof Γ (dividesF p (mul (two t) v))) :
    Proof Γ (dividesF p (mul (two (Laver.Arith.next t)) v)) := by
  have e : Proof Γ (.eq (mul (mul (two t) v) (num 2))
      (mul (two (Laver.Arith.next t)) v)) :=
    tr (mulAssoc _ _ _) (tr (mulL (two t) (timesTwoSwap v))
      (tr (sym (mulAssoc _ _ _)) (mulR v (sym (.base (.powS (num 2) t))))))
  exact divCongr e (timesDvd (num 2) d)

private theorem splitOdd (x k : Term n) :
    Proof Γ (.eq (mul (two x) (add (num 1) (mul (num 2) k)))
      (add (two x) (mul (two (Laver.Arith.next x)) k))) := by
  let y := mul (two (Laver.Arith.next x)) k
  have f : Proof Γ (.eq (mul (two x) (mul (num 2) k)) y) :=
    tr (sym (mulAssoc _ _ _)) (mulR k (sym (.base (.powS (num 2) x))))
  exact tr (mulAdd _ _ _) (tr (addL _ f) (addR y (mulOneRight _)))

private theorem peelProduct (e : Proof Γ (.eq v (add (num 1) (mul (num 2) k))))
    (a : Proof Γ (dividesF p (mul (two t) v)))
    (b : Proof Γ (dividesF p (two (Laver.Arith.next t)))) :
    Proof Γ (dividesF p (two t)) := by
  have g := tr (mulL (two t) e) (tr (splitOdd t k) (addSwap _ _))
  exact splitDivisor (sym g) (timesDvd k b) a

private def carry (p x v t : Term n) : Form n :=
  .and (dividesF p (mul (two t) v)) (.imp (dividesF p (two t)) (dividesF p (two x)))

private theorem carrySub (p x v t : Term n) (σ : Laver.Arith.Sub n m) :
    (carry p x v t).sub σ = carry (p.sub σ) (x.sub σ) (v.sub σ) (t.sub σ) := by
  simp only [carry, Form.and, Form.sub, dividesF, Form.ex, Term.sub, upTerm, two] <;> rfl

private theorem carryCongr (e : Proof Γ (.eq t z)) (h : Proof Γ (carry p x v t)) :
    Proof Γ (carry p x v z) := by
  have f := Proof.replace (carry p.lift x.lift v.lift (var 0)) e
  simp only [Form.inst, carrySub, Term.sub, unplug] at f
  exact f h

private theorem carryNext (e : Proof Γ (.eq v (add (num 1) (mul (num 2) k))))
    (h : Proof Γ (carry p x v t)) : Proof Γ (carry p x v (Laver.Arith.next t)) := by
  let b := dividesF p (two (Laver.Arith.next t))
  have d := peelProduct (e.more b) (h.fst.more b) (.here _ _)
  exact .pair (stepProduct h.fst) (.intro ((h.snd.more b).mp d))

private theorem carryAll (e : Proof Γ (.eq v (add (num 1) (mul (num 2) k))))
    (h : Proof Γ (dividesF p (mul (two x) v))) (z : Term n) :
    Proof Γ (carry p x v (add x z)) := by
  let q := carry p.lift x.lift v.lift (add x.lift (var 0))
  have allq : Proof Γ (.all q) := by
    refine .mp (.mp (.base (.induction q)) ?_) (.gen (.intro ?_))
    · simp only [q, Form.inst, carrySub, Term.sub, unplug]
      have base : Proof Γ (carry p x v x) := .pair h (.intro (.here _ _))
      exact carryCongr (sym (.base (.add0 x))) base
    · simp only [q, Form.sub, carrySub, Term.sub, skeep]
      have u := carryNext ((shiftEqual e).more q) (Proof.here q (raiseCtx Γ))
      exact carryCongr (sym (.base (.addS x.lift (var 0)))) u
  have y := allq.spec z
  simp only [q, Form.inst, carrySub, Term.sub, unplug] at y
  exact y

private theorem remOne (hr : Proof Γ (.lt r (num 2)))
    (rem : Proof Γ (residue (num 2) v r)) (hne : Proof Γ (.neg (dividesF (num 2) v))) :
    Proof Γ (.eq r (num 1)) := by
  let b := Form.neg (.lt (num 0) r)
  have zero := antisymmGap r (num 0) (notLtZero _) (Proof.here b Γ)
  have even := Projection.multipleOfZero (smallCongr (rem.more b) zero)
  have pos : Proof Γ (.lt (num 0) r) := .reductio even (hne.more b)
  have le := rightLt hr (.base (.numeral 1))
  exact antisymmGap r (num 1)
    (.negI (rightLt (.here _ _) (.base (.numeral 0))) ((noReverseSucc pos).more _))
    (.negI (le.more _) (noReverseSucc (.here _ _)))

private theorem oddPart (hne : Proof Γ (.neg (dividesF (num 2) v))) :
    Proof Γ (residue (num 2) v (num 1)) := by
  have pos : Proof Γ (.lt (num 0) (num 2)) :=
    rightLt (positiveSucc (num 1)) (sym (.base (.numeral 1)))
  let q := Form.and (.lt (var 0) (num 2)) (residue (num 2) v.lift (var 0))
  apply Proof.exE (p := q) (Exact.representative pos v)
  rw [residueLift]
  have k := shiftProof hne
  change Proof _ (.neg (dividesF (num 2) v).lift) at k
  rw [divLift] at k
  have w := Proof.here q (raiseCtx Γ)
  exact smallCongr w.snd (remOne w.fst w.snd (k.more q))

private theorem liftEven (h : Proof Γ (dividesF (num 2) v)) (x : Term n) :
    Proof Γ (dividesF (two (Laver.Arith.next x)) (mul (two x) v)) := by
  let b := Form.eq v.lift (mul (num 2) (var 0))
  apply Proof.exE (p := b) h
  rw [divLift]
  exact divIntro (var 0) (tr (mulL (two x.lift) (Proof.here b _))
    (tr (sym (mulAssoc _ _ _)) (mulR (var 0) (sym (.base (.powS (num 2) x.lift))))))

private theorem stripOdd (hd : Proof Γ (dividesF p (two s)))
    (hs : Proof Γ (.lt x s)) (hu : Proof Γ (dividesF p (mul (two x) v)))
    (e : Proof Γ (.eq v (add (num 1) (mul (num 2) k)))) :
    Proof Γ (dividesF p (two x)) := by
  let a := Form.eq s.lift (add x.lift (Laver.Arith.next (var 0)))
  apply Proof.exE (p := a) ((Proof.base (.ldef x s)).fst.mp hs)
  rw [divLift]
  have w := carryAll ((shiftEqual e).more a) ((raiseDvd hu).more a) (Laver.Arith.next (var 0))
  exact w.snd.mp (divCongr (twoEq (Proof.here a _)) ((raiseDvd hd).more a))

private theorem residueFactor (hv : Proof Γ (valueF s x u))
    (e : Proof Γ (.eq u (mul (two x) v))) :
    Proof Γ (residue (two (Laver.Arith.next x)) u (two x)) := by
  let b := dividesF (num 2) v
  have even := divCongr (sym (e.more b)) (liftEven (Proof.here b Γ) x)
  have odd : Proof Γ (.neg b) := .negI even (hv.snd.snd.more b)
  let q := Form.eq v.lift (add (num 1) (mul (num 2) (var 0)))
  apply Proof.exE (p := q) (oddPart odd)
  rw [residueLift]
  exact putResidue (var 0) (tr ((shiftEqual e).more q)
    (tr (mulL (two x.lift) (Proof.here q _)) (splitOdd x.lift (var 0))))

/-- An integer of exact valuation x is congruent to 2^x modulo 2^(x+1). -/
theorem residueAtValue (v : Proof Γ (valueF s x u)) :
    Proof Γ (residue (two (Laver.Arith.next x)) u (two x)) := by
  let a := Form.eq u.lift (mul (two x.lift) (var 0))
  apply Proof.exE (p := a) v.snd.fst
  rw [residueLift]
  have w := shiftProof v
  rw [liftValue] at w
  exact residueFactor (v := var 0) (w.more a) (Proof.here a _)

/-- A divisor of a power of two that divides u also divides the exact
power of two in u. No assumption that p is itself a power is required. -/
theorem dvdByValue (hd : Proof Γ (dividesF p (two s))) (hv : Proof Γ (valueF s x u))
    (hu : Proof Γ (dividesF p u)) : Proof Γ (dividesF p (two x)) := by
  let a := Form.eq u.lift (add (two x.lift) (mul (two (Laver.Arith.next x.lift)) (var 0)))
  apply Proof.exE (p := a) (residueAtValue hv)
  rw [divLift]
  have e := tr (Proof.here a (raiseCtx Γ)) (sym (splitOdd x.lift (var 0)))
  exact stripOdd (k := var 0) ((raiseDvd hd).more a) ((shiftLess hv.fst).more a)
    (divCongr e ((raiseDvd hu).more a)) (.refl _)

end LTF.D.Internal.Step
