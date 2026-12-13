import LTF.D.Mark
import LTF.D.Shift

/-! Valuation order and functionality extracted from the arithmetic
graph. These implications work in any PA context and use no hypothesis
about the existence of smaller tables. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Step (C raiseEntry)
open LTF.D.Internal.Coordinates (actionLift)

variable {n : Nat} {Γ : Context n} {s M a x y z u w : Term n}

theorem factor (e : Proof Γ (.eq x (add y u)))
    (h : Proof Γ (dividesF (two x) z)) : Proof Γ (dividesF (two y) z) := by
  let p := Form.eq z.lift (mul (two x.lift) (var 0))
  apply Proof.exE (p := p) h
  rw [divLift]
  have k : Proof (raiseCtx Γ) (.eq x.lift (add y.lift u.lift)) := shiftEqual e
  have r := tr (twoEq (k.more p)) (twoSum y.lift u.lift)
  exact divIntro (mul (two u.lift) (var 0))
    (tr (Proof.here p _) (tr (mulR (var 0) r) (mulAssoc _ _ _)))

theorem lowerPower (h : Proof Γ (dividesF (two x) z))
    (b : Proof Γ (.neg (.lt x y))) : Proof Γ (dividesF (two y) z) := by
  let p := Form.eq x.lift (add y.lift (var 0))
  apply Proof.exE (p := p) ((gapOfNot y x).closed.mp b)
  rw [divLift]
  have k := shiftProof h
  rw [divLift] at k
  exact factor (u := var 0) (Proof.here p _) (k.more p)

theorem bound (h : Proof Γ (dividesF (two x) z)) (k : Proof Γ (valueF s y z)) :
    Proof Γ (.neg (.lt y x)) := by
  let p := Form.lt y x
  have t := lowerPower (h.more p) (noReverseSucc (Proof.here p Γ))
  exact .negI t (k.snd.snd.more p)

theorem strict (h : Proof Γ (dividesF (two (Laver.Arith.next x)) z))
    (k : Proof Γ (valueF s y z)) : Proof Γ (.lt x y) :=
  ltOfNotGt (selfNext x) (bound h k)

theorem higher (h : Proof Γ (.lt x y)) (k : Proof Γ (valueF s y z)) :
    Proof Γ (dividesF (two (Laver.Arith.next x)) z) :=
  lowerPower k.snd.fst (noReverseSucc h)

theorem unique (h : Proof Γ (valueF s x z)) (k : Proof Γ (valueF s y z)) :
    Proof Γ (.eq x y) :=
  antisymmGap x y (bound k.snd.fst h) (bound h.snd.fst k)

theorem nonzero (h : Proof Γ (valueF s y z)) : Proof Γ (.neg (.eq z (num 0))) := by
  let p := Form.eq z (num 0)
  let d := two (Laver.Arith.next y)
  have r : Proof (p :: Γ) (dividesF d z) :=
    divIntro (num 0) (tr (Proof.here p Γ) (sym (.base (.mul0 d))))
  exact .negI r (h.snd.snd.more p)

theorem power (h : Proof Γ (valueF s y (two x))) : Proof Γ (.eq y x) := by
  have lo : Proof Γ (dividesF (two x) (two x)) :=
    divIntro (num 1) (sym (mulOneRight _))
  let p := Form.lt x y
  have hi := Projection.powerLt (Proof.here p Γ)
  have e := ((excludeDivisor (two y) (two x)).closed.mp hi).mp ((nonzero h).more p)
  exact antisymmGap y x (bound lo h) (.negI (h.snd.fst.more p) e)

theorem readValue (h : Proof Γ (actionF s M a x y))
    (c : Proof Γ (C (two s) M a (two x) z)) : Proof Γ (valueF s y z) := by
  let p := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := p) h.snd
  rw [liftValue]
  have k := Proof.here p (raiseCtx Γ)
  have e := ((entryProof (two s.lift) M.lift a.lift (two x.lift) (var 0) z.lift).closed.mp
    k.fst).mp ((raiseEntry c).more p)
  exact Projection.valueCongr k.snd e

theorem single (h : Proof Γ (actionF s M a x y)) (k : Proof Γ (actionF s M a x w)) :
    Proof Γ (.eq y w) := by
  let p := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := p) h.snd
  simp only [Form.lift, Form.sub, shiftEq]
  have r := shiftProof k
  rw [actionLift] at r
  have u := Proof.here p (raiseCtx Γ)
  exact unique u.snd (readValue (r.more p) u.fst)

def singleRule (s M a x y w : Term n) : Form n :=
  .imp (actionF s M a x y) (.imp (actionF s M a x w) (.eq y w))

theorem singleOpen (s M a x y w : Term n) : Proof [] (singleRule s M a x y w) :=
  .intro (.intro (single ((Proof.here (actionF s M a x y) []).more
    (actionF s M a x w)) (.here _ _)))

def singleSentence : Form 0 :=
  close (singleRule (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 6)

theorem singleProof : PA singleSentence :=
  closeProof (n := 6) (singleOpen (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
