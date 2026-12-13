import LTF.D.LeastPeriod
import LTF.D.PowerVal

/-! Zero tests are invariant under replacing an input by one of
the same valuation. The modulus may be a divisor of the ambient
power, so the result can also be used on projected table entries. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (var num add mul)
variable {n : Nat} {Γ : Context n} {d p s x u v i j M a : Term n}

theorem dvdChain (h : Proof Γ (dividesF p d)) (k : Proof Γ (dividesF d u)) :
    Proof Γ (dividesF p u) := by
  let b := Form.eq u.lift (mul d.lift (var 0))
  let c := Form.eq d.lift.lift (mul p.lift.lift (var 0))
  apply Proof.exE (p := b) k
  rw [divLift]
  apply Proof.exE (p := c) ((raiseDvd h).more b)
  rw [divLift]
  have e := (shiftEqual (Proof.here b (raiseCtx Γ))).more c
  exact divIntro (mul (var 0) (var 1))
    (tr e (tr (mulR (var 1) (Proof.here c _)) (mulAssoc _ _ _)))

theorem residueFactorDvd (h : Proof Γ (dividesF p d)) (r : Proof Γ (residue d u i)) :
    Proof Γ (.iff (dividesF p i) (dividesF p u)) := by
  let b := Form.eq u.lift (add i.lift (mul d.lift (var 0)))
  let c := Form.eq d.lift.lift (mul p.lift.lift (var 0))
  apply Proof.exE (p := b) r
  change Proof _ (.iff (dividesF p i).lift (dividesF p u).lift)
  rw [divLift, divLift]
  apply Proof.exE (p := c) ((raiseDvd h).more b)
  change Proof _ (.iff (dividesF p.lift i.lift).lift (dividesF p.lift u.lift).lift)
  rw [divLift, divLift]
  have e := tr ((shiftEqual (Proof.here b (raiseCtx Γ))).more c)
    (addL i.lift.lift (mulR (var 1) (Proof.here c _)))
  have k := preserveDivisibility (Γ := c :: raiseCtx (b :: raiseCtx Γ))
    p.lift.lift i.lift.lift (var 1) (var 0)
  exact .pair (.intro (divCongr (sym (e.more _)) ((k.fst.more _).mp (.here _ _))))
    (.intro ((k.snd.more _).mp (divCongr (e.more _) (.here _ _))))

theorem changeMultiple (hd : Proof Γ (dividesF d (two s)))
    (hp : Proof Γ (dividesF p d)) (hu : Proof Γ (valueF s x u))
    (hv : Proof Γ (dividesF (two x) v))
    (r : Proof Γ (residue d u i)) (t : Proof Γ (residue d v j))
    (l : Proof Γ (dividesF p i)) : Proof Γ (dividesF p j) := by
  have w := dvdByValue (dvdChain hp hd) hu ((residueFactorDvd hp r).fst.mp l)
  exact (residueFactorDvd hp t).snd.mp (dvdChain w hv)

theorem changeAtLeast (f : Proof Γ (active d M a)) (hd : Proof Γ (dividesF d (two s)))
    (hu : Proof Γ (valueF s x u)) (hv : Proof Γ (dividesF (two x) v))
    (bi : Proof Γ (.lt i d)) (bj : Proof Γ (.lt j d))
    (r : Proof Γ (residue d u i)) (t : Proof Γ (residue d v j))
    (z : Proof Γ (C d M a i (num 0))) (k : Proof Γ (leastZero d M a p)) :
    Proof Γ (C d M a j (num 0)) := by
  have l := dividesOfZero f k.fst k.snd.fst k.snd.snd.fst k.snd.snd.snd bi z
  exact multipleZero f k.snd.fst k.snd.snd.fst bj
    (changeMultiple hd (leastDivides f k) hu hv r t l)

theorem changeZero (f : Proof Γ (active d M a)) (hd : Proof Γ (dividesF d (two s)))
    (hu : Proof Γ (valueF s x u)) (hv : Proof Γ (dividesF (two x) v))
    (bi : Proof Γ (.lt i d)) (bj : Proof Γ (.lt j d))
    (r : Proof Γ (residue d u i)) (t : Proof Γ (residue d v j))
    (z : Proof Γ (C d M a i (num 0))) : Proof Γ (C d M a j (num 0)) := by
  let b := Form.lt (num 0) i
  apply byCases b (.neg b) _ (.intro (.here _ _)) <;> apply Proof.intro
  · let k := leastZero d.lift M.lift a.lift (var 0)
    apply Proof.exE (p := k) (minZero (Proof.here b Γ) (bi.more b) (z.more b))
    rw [entryLift]
    have w := shiftProof (hu.more b)
    rw [liftValue] at w
    exact changeAtLeast ((shiftActive (f.more b)).more k) ((raiseDvd (hd.more b)).more k)
      (w.more k) ((raiseDvd (hv.more b)).more k) ((shiftLess (bi.more b)).more k)
      ((shiftLess (bj.more b)).more k) ((raiseResidue (r.more b)).more k)
      ((raiseResidue (t.more b)).more k) ((raiseEntry (z.more b)).more k)
      (Proof.here k _)
  · have e := antisymmGap i (num 0) (notLtZero i) (Proof.here (.neg b) Γ)
    have h : Proof Γ (dividesF d d) := divIntro (num 1) (sym (mulOneRight d))
    have l := Projection.multipleOfZero (smallCongr ((sameResidue d i).more (.neg b)) e)
    have k := changeMultiple (hd.more _) (h.more _) (hu.more _) (hv.more _)
      (r.more _) (t.more _) l
    have q := residueUnique (bj.more _) ((zeroInside f.snd.fst).more _)
      (sameResidue d j) (residueOfDvd k)
    exact moveColumn ((zeroColumn f.fst f.snd.fst f.snd.snd).more _) (sym q)

end LTF.D.Internal.Step
