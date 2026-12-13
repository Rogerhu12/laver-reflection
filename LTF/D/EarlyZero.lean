import LTF.D.Shift

/-! In PA, every row with positive address has a zero at a positive
column strictly before the modulus. Without such a zero the entry
in each positive column would be larger than its column index. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)

variable {n m : Nat} {Γ : Context n} {d M a b x u : Term n}

def interiorZero (d M a : Term n) : Form n :=
  .ex (.and (.lt (num 0) (var 0)) (.and (.lt (var 0) d.lift)
    (C d.lift M.lift a.lift (var 0) (num 0))))

theorem shiftNoInterior (k : Proof Γ (.neg (interiorZero d M a))) :
    Proof (raiseCtx Γ) (.neg (interiorZero d.lift M.lift a.lift)) := by
  have h := shiftProof k
  simp only [interiorZero, Form.lift, Form.ex, Form.and, Form.sub, entrySub,
    Term.sub, upTerm, shiftEq] at h
  exact h

theorem excludeInterior (k : Proof Γ (.neg (interiorZero d M a)))
    (pos : Proof Γ (.lt (num 0) b)) (bd : Proof Γ (.lt b d))
    (v : Proof Γ (C d M a b x)) : Proof Γ (.neg (.eq x (num 0))) := by
  let e := Form.eq x (num 0)
  apply Proof.negI (q := interiorZero d M a)
  · apply Proof.exI b
    simp only [Form.inst, Form.and, Form.sub, entrySub, Term.sub, unplug]
    exact .pair (pos.more e) (.pair (bd.more e) (moveEntry (v.more e) (.here _ _)))
  · exact k.more e

def leads (d M a b : Term n) : Form n :=
  .ex (.and (.lt b.lift (var 0)) (.and (.lt (var 0) d.lift)
    (C d.lift M.lift a.lift b.lift (var 0))))

theorem leadsSub (d M a b : Term n) (σ : Laver.Arith.Sub n m) :
    (leads d M a b).sub σ =
      leads (d.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [leads, Form.ex, Form.and, Form.sub, entrySub, upTerm, Term.sub] <;> rfl

theorem leadsLift (d M a b : Term n) :
    (leads d M a b).lift = leads d.lift M.lift a.lift b.lift := by
  simp only [Form.lift, leadsSub, shiftEq]

theorem leadsIntro (bx : Proof Γ (.lt b x)) (xd : Proof Γ (.lt x d))
    (v : Proof Γ (C d M a b x)) : Proof Γ (leads d M a b) := by
  apply Proof.exI x
  simp only [Form.inst, Form.and, Form.sub, entrySub, Term.sub, unplug]
  exact .pair bx (.pair xd v)

theorem leadsBound (h : Proof Γ (leads d M a b)) : Proof Γ (.lt b d) := by
  apply Proof.exE h
  simp only [Form.lift, Form.sub, shiftEq]
  exact ltTrans (b := var 0) (.fst (.here _ _)) (.fst (.snd (.here _ _)))

theorem leadsOne (f : Proof Γ (active d M a)) (ha : Proof Γ (.lt (num 0) a))
    (k : Proof Γ (.neg (interiorZero d M a))) : Proof Γ (leads d M a (num 1)) := by
  let p := datum d.lift M.lift a.lift (num 1) (var 0)
  apply Proof.exE (p := p) (firstGrowth f.fst f.snd.fst f.snd.snd)
  have v := Proof.here p (raiseCtx Γ)
  have ne := excludeInterior ((shiftNoInterior k).more p)
    (rightLt (selfNext (num 0)) (sym (.base (.numeral 0))))
    ((shiftLess f.snd.fst).more p) v.snd.fst
  have h := nextInside ((shiftLess ha).more p) (v.snd.snd.mp ne)
  rw [leadsLift]
  exact leadsIntro (leftLt (.base (.numeral 0)) h) v.fst v.snd.fst

/-- The recursion supplies a common output for the two products.
It cannot vanish in the new column, so the rise theorem applies to the
row indexed by the old output. -/
theorem leadsStepAux (f : Proof Γ (active d M a))
    (k : Proof Γ (.neg (interiorZero d M a))) (bx : Proof Γ (.lt b x))
    (xd : Proof Γ (.lt x d)) (v : Proof Γ (C d M a b x))
    (du : Proof Γ (datum d M a (num 1) u)) :
    Proof Γ (leads d M a (Laver.Arith.next b)) := by
  let t := Laver.Arith.next b
  have hb := ltTrans bx xd
  have ht := nextInside bx xd
  have pos : Proof Γ (.lt (num 0) t) :=
    ltOfNotGt (selfNext _) (.negI ((cancelSuccLt _ _).closed.mp (.here _ _)) (notLtZero _))
  have col := (firstAt d M b f.fst hb).fst.mp ht
  have r := (dynamicStep d M a b x u t).closed.mp f.fst
  have z := (r.mp (.pair f.snd.snd (.pair hb f.snd.fst))).mp
    (.pair col (.pair v du.snd.fst))
  let p := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift a.lift t.lift (var 0)) (C d.lift M.lift x.lift u.lift (var 0)))
  apply Proof.exE (p := p) z
  have y := Proof.here p (raiseCtx Γ)
  have ne := excludeInterior ((shiftNoInterior k).more p)
    ((shiftLess pos).more p) ((shiftLess ht).more p) y.snd.fst
  have g := tableRise ((validLift f.fst).more p) ((shiftLess f.snd.fst).more p)
    ((shiftLess xd).more p) ((shiftLess du.fst).more p) y.snd.snd
  rw [leadsLift]
  exact leadsIntro (nextInside ((shiftLess bx).more p) (g.mp ne)) y.fst y.snd.fst

theorem leadsStepEntry (f : Proof Γ (active d M a))
    (k : Proof Γ (.neg (interiorZero d M a))) (bx : Proof Γ (.lt b x))
    (xd : Proof Γ (.lt x d)) (v : Proof Γ (C d M a b x)) :
    Proof Γ (leads d M a (Laver.Arith.next b)) := by
  let p := datum d.lift M.lift a.lift (num 1) (var 0)
  apply Proof.exE (p := p) (firstGrowth f.fst f.snd.fst f.snd.snd)
  rw [leadsLift]
  exact leadsStepAux ((shiftActive f).more p) ((shiftNoInterior k).more p)
    ((shiftLess bx).more p) ((shiftLess xd).more p) ((raiseEntry v).more p) (.here p _)

theorem leadsStep (f : Proof Γ (active d M a))
    (k : Proof Γ (.neg (interiorZero d M a))) (h : Proof Γ (leads d M a b)) :
    Proof Γ (leads d M a (Laver.Arith.next b)) := by
  let p := Form.and (.lt b.lift (var 0)) (.and (.lt (var 0) d.lift)
    (C d.lift M.lift a.lift b.lift (var 0)))
  apply Proof.exE (p := p) h
  have v := Proof.here p (raiseCtx Γ)
  rw [leadsLift]
  exact leadsStepEntry ((shiftActive f).more p) ((shiftNoInterior k).more p)
    v.fst v.snd.fst v.snd.snd

theorem leadsBeyond (f : Proof Γ (active d M a)) (ha : Proof Γ (.lt (num 0) a))
    (k : Proof Γ (.neg (interiorZero d M a))) :
    Proof Γ (.lt (Laver.Arith.next d) d) := by
  let p := leads d.lift M.lift a.lift (var 0)
  have seed : Proof Γ (p.inst (num 1)) := by
    simp only [p, Form.inst, leadsSub, Term.sub, unplug]
    exact leadsOne f ha k
  have step : Proof (raiseCtx Γ) (.imp p (p.sub (succSub n))) := by
    apply Proof.intro
    simp only [p, leadsSub, Term.sub, skeep]
    exact leadsStep ((shiftActive f).more p) ((shiftNoInterior k).more p) (.here p _)
  have endpt := (Proof.gen (Γ := Γ) (nonzeroInduction p seed step)).spec d
  rw [instSucc] at endpt
  simp only [p, Form.inst, leadsSub, Term.sub, unplug] at endpt
  exact leadsBound endpt

theorem earlyZero (f : Proof Γ (active d M a)) (ha : Proof Γ (.lt (num 0) a)) :
    Proof Γ (.ex (.and (.lt (num 0) (var 0)) (.and (.lt (var 0) d.lift)
      (C d.lift M.lift a.lift (var 0) (num 0))))) := by
  let k := Form.neg (interiorZero d M a)
  exact .reductio (leadsBeyond (f.more k) (ha.more k) (.here _ _))
    (noReverse (selfNext d))

/-- Quantifier order: modulus, table code, row index. -/
def earlyZeroSentence : Form 0 :=
  close (Form.imp (active (var 2) (var 1) (var 0)) (.imp (.lt (num 0) (var 0))
    (interiorZero (var 2) (var 1) (var 0))) : Form 3)

theorem earlyZeroProof : PA earlyZeroSentence := by
  let f := active (var 2 : Term 3) (var 1) (var 0)
  let a := Form.lt (num 0 : Term 3) (var 0)
  exact closeProof (n := 3) (.intro (.intro (earlyZero ((Proof.here f []).more a) (.here a [f]))))

end LTF.D.Internal.Step
