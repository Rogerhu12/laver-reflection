import LTF.D.Origin

/-! Express strict motion at one input in terms of divisibility of an
actual cell. This also treats the case of a zero entry, where there is
no unsaturated action. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C entrySub datum findEntry raiseEntry)
open LTF.D.Internal.Coordinates (actionSub)

variable {n m : Nat} {Γ : Context n} {s M a x y z : Term n}

def increases (s M a x : Term n) : Form n :=
  .all (.imp (actionF s.lift M.lift a.lift x.lift (var 0)) (.lt x.lift (var 0)))

def divisible (s M a x : Term n) : Form n :=
  .all (.imp (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (dividesF (two (Laver.Arith.next x.lift)) (var 0)))

theorem increasesSub (s M a x : Term n) (σ : Laver.Arith.Sub n m) :
    (increases s M a x).sub σ =
      increases (s.sub σ) (M.sub σ) (a.sub σ) (x.sub σ) := by
  simp only [increases, Form.sub, actionSub, Term.sub, upTerm] <;> rfl

theorem divisibleSub (s M a x : Term n) (σ : Laver.Arith.Sub n m) :
    (divisible s M a x).sub σ =
      divisible (s.sub σ) (M.sub σ) (a.sub σ) (x.sub σ) := by
  simp only [divisible, Form.sub, entrySub, dividesF, Form.ex, two,
    Laver.Arith.next, upTerm, Term.sub] <;> rfl

theorem shiftIncreases (h : Proof Γ (increases s M a x)) :
    Proof (raiseCtx Γ) (increases s.lift M.lift a.lift x.lift) := by
  have k := shiftProof h
  simp only [Form.lift, increasesSub, shiftEq] at k
  exact k

theorem applyIncrease (h : Proof Γ (increases s M a x))
    (r : Proof Γ (actionF s M a x y)) : Proof Γ (.lt x y) := by
  have k := h.spec y
  simp only [Form.inst, actionSub, Form.sub, Term.sub, unplug] at k
  exact k.mp r

theorem byDivisibility (h : Proof Γ (divisible s M a x))
    (r : Proof Γ (actionF s M a x y)) : Proof Γ (.lt x y) := by
  let p := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := p) r.snd
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here p (raiseCtx Γ)
  exact strict ((h.fresh.more p).mp k.fst) k.snd

theorem increaseFromCell (h : Proof Γ (divisible s M a x)) :
    Proof Γ (increases s M a x) := by
  have d := shiftProof h
  simp only [Form.lift, divisibleSub, shiftEq] at d
  let p := actionF s.lift M.lift a.lift x.lift (var 0)
  exact .gen (.intro (byDivisibility (d.more p) (.here _ _)))

theorem cellRange (f : Proof Γ (tableOK s M)) (ha : Proof Γ (.lt a (two s)))
    (hx : Proof Γ (.lt x s)) (c : Proof Γ (C (two s) M a (two x) z)) :
    Proof Γ (.lt z (two s)) := by
  let p := datum (two s.lift) M.lift a.lift (two x.lift) (var 0)
  have r := findEntry f.snd.snd.snd f.snd.fst ha (Projection.powerLt hx)
  apply Proof.exE (p := p) r
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here p (raiseCtx Γ)
  have e := ((entryProof (two s.lift) M.lift a.lift (two x.lift) z.lift (var 0)).closed.mp
    ((raiseEntry c).more p)).mp k.snd.fst
  exact leftLt e k.fst

theorem cellNonzero (h : Proof Γ (increases s M a x)) (hx : Proof Γ (.lt x s))
    (c : Proof Γ (C (two s) M a (two x) z)) (hz : Proof Γ (.lt z (two s)))
    (ne : Proof Γ (.neg (.eq z (num 0)))) :
    Proof Γ (dividesF (two (Laver.Arith.next x)) z) := by
  let p := valueF s.lift (var 0) z.lift
  apply Proof.exE (p := p) (((valueExists s z).closed.mp hz).mp ne)
  rw [divLift]
  have k := Proof.here p (raiseCtx Γ)
  have r : Proof (p :: raiseCtx Γ) (actionF s.lift M.lift a.lift x.lift (var 0)) := by
    refine .pair ((shiftLess hx).more p) (.exI z.lift ?_)
    change Proof _ ((Form.and (C (two s.lift.lift) M.lift.lift a.lift.lift
      (two x.lift.lift) (var 0)) (valueF s.lift.lift (var 1) (var 0))).inst z.lift)
    simp only [Form.inst, Form.and, Form.sub, entrySub, Projection.valueSub,
      two, Term.sub, unplug]
    exact .pair ((raiseEntry c).more p) k
  exact higher (applyIncrease ((shiftIncreases h).more p) r) k

theorem cellMultiple (f : Proof Γ (tableOK s M)) (ha : Proof Γ (.lt a (two s)))
    (hx : Proof Γ (.lt x s)) (h : Proof Γ (increases s M a x))
    (c : Proof Γ (C (two s) M a (two x) z)) :
    Proof Γ (dividesF (two (Laver.Arith.next x)) z) := by
  let p := Form.eq z (num 0)
  have hz := cellRange f ha hx c
  apply Step.byCases p (.neg p) _ (.intro (.here _ _))
  · exact .intro (divIntro (num 0) (tr (Proof.here p Γ) (sym (.base (.mul0 _)))))
  · exact .intro (cellNonzero (h.more (.neg p)) (hx.more _) (c.more _) (hz.more _) (.here _ _))

theorem cellFromIncrease (f : Proof Γ (tableOK s M)) (ha : Proof Γ (.lt a (two s)))
    (hx : Proof Γ (.lt x s)) (h : Proof Γ (increases s M a x)) :
    Proof Γ (divisible s M a x) := by
  let p := C (two s.lift) M.lift a.lift (two x.lift) (var 0)
  exact .gen (.intro (cellMultiple ((Path.raiseOK f).more p) ((shiftLess ha).more p)
    ((shiftLess hx).more p) ((shiftIncreases h).more p) (.here _ _)))

def motionRule (s M a x : Term n) : Form n :=
  .imp (tableOK s M) (.imp (.lt a (two s)) (.imp (.lt x s)
    (.iff (increases s M a x) (divisible s M a x))))

theorem motionOpen (s M a x : Term n) : Proof [] (motionRule s M a x) := by
  let f := tableOK s M
  let p := Form.lt a (two s)
  let q := Form.lt x s
  let r := increases s M a x
  let ctx := [q,p,f]
  have k := cellFromIncrease ((((Proof.here f []).more p).more q).more r)
    (((Proof.here p [f]).more q).more r) ((Proof.here q [p,f]).more r) (Proof.here r ctx)
  have u := increaseFromCell (Proof.here (divisible s M a x) ctx)
  exact .intro (.intro (.intro (.pair (.intro k) (.intro u))))

def motionSentence : Form 0 :=
  close (motionRule (var 3) (var 2) (var 1) (var 0) : Form 4)

theorem motionProof : PA motionSentence :=
  closeProof (n := 4) (motionOpen (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
