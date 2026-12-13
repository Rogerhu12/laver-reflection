import LTF.D.FirstJump

/-! Both endpoints for the first jump follow from the index formula.
The only upper bound needed is at the last digit. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num add)

variable {n : Nat} {Γ : Context n} {H i j K x y : Term n}

theorem raiseNotLt (v : Proof Γ (.neg (.lt x y))) :
    Proof (raiseCtx Γ) (.neg (.lt x.lift y.lift)) := by
  have h := shiftProof v
  simp only [Form.lift, Form.sub, shiftEq] at h
  exact h

theorem notBack (v : Proof Γ (.lt x (Laver.Arith.next y))) :
    Proof Γ (.neg (.lt y x)) := .negI (v.more _) (noReverseSucc (.here _ _))

theorem weakLeft {z : Term n} (h : Proof Γ (.neg (.lt y x))) (l : Proof Γ (.lt y z)) :
    Proof Γ (.lt x z) :=
  ((gapLeft x y z).closed.mp ((gapOfNot x y).closed.mp h)).mp l

theorem landingStrict (H i : Term n) :
    Proof Γ (.lt (landing H i) (landing H (Laver.Arith.next i))) :=
  rightLt (ltTrans (Block.afterAdd (landing H i) (stridePos H i)) (selfNext _))
    (sym (landingStep H i))

theorem landingCongr (H : Term n) (e : Proof Γ (.eq i j)) :
    Proof Γ (.eq (landing H i) (landing H j)) :=
  tr (addR (stride H i) e)
    (addL j (mulL (Laver.Arith.next H) (Block.powCongr (num 2) e)))

theorem landingDistance (H i : Term n) :
    Proof Γ (.all (.neg (.lt (landing H.lift (add i.lift (var 0))) (landing H.lift i.lift)))) := by
  let p : Form (n+1) := .neg (.lt (landing H.lift (add i.lift (var 0))) (landing H.lift i.lift))
  refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
  · simp only [p, Form.inst, Form.sub, landingSub, Term.sub, unplug]
    exact .negI (leftLt (sym (landingCongr H (.base (.add0 i)))) (.here _ _))
      (irreflexive _)
  · simp only [p, Form.sub, landingSub, Term.sub, skeep]
    have h := rightLt (Γ := p :: raiseCtx Γ) (landingStrict H.lift (add i.lift (var 0)))
      (sym (landingCongr H.lift (.base (.addS i.lift (var 0)))))
    exact .negI (ltTrans (h.more _) (.here _ _)) ((Proof.here p _).more _)

theorem landingMono (H : Term n) (l : Proof Γ (.neg (.lt j i))) :
    Proof Γ (.neg (.lt (landing H j) (landing H i))) := by
  let p := Form.eq j.lift (add i.lift (var 0))
  apply Proof.exE (p := p) ((gapOfNot i j).closed.mp l)
  simp only [Form.lift, Form.sub, landingSub, shiftEq]
  have z := (landingDistance (Γ := p :: raiseCtx Γ) H.lift i.lift).spec (var 0)
  simp only [Form.inst, Form.sub, landingSub, Term.sub, unplug] at z
  have e := landingCongr H.lift (Proof.here p (raiseCtx Γ))
  exact .negI (leftLt (sym (e.more _)) (.here _ _)) (z.more _)

theorem landingFloor (H i : Term n) :
    Proof Γ (.neg (.lt (landing H i) (Laver.Arith.next H))) :=
  .negI (rightLt (.here _ _) (sym (landingZero H))) (landingMono H (notLtZero i))

theorem roomFrom (v : Proof Γ (.lt (landing H H) K)) : Proof Γ (room K H) := by
  let p := Form.lt (var 0) (Laver.Arith.next H.lift)
  have m := landingMono H.lift (notBack (Proof.here p (raiseCtx Γ)))
  exact .gen (.intro (weakLeft m ((shiftLess v).more p)))

end LTF.D.Internal.Exact
