import LTF.D.JumpBounds

/-! Column number j+1 uses a common displacement of j strides
after the first jump. The table needs to cover its last point. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add mul)

variable {n m : Nat} {Γ : Context n} {H K i j t q : Term n}

def offset (H j : Term n) := mul (stride H H) j
def point (H j i : Term n) := add (landing H i) (offset H j)
def covered (K H j : Term n) := Form.lt (point H j H) K

theorem offsetSub (H j : Term n) (σ : Laver.Arith.Sub n m) :
    (offset H j).sub σ = offset (H.sub σ) (j.sub σ) := by
  simp only [offset, stride, two, Laver.Arith.next, Term.sub]

theorem pointSub (H j i : Term n) (σ : Laver.Arith.Sub n m) :
    (point H j i).sub σ = point (H.sub σ) (j.sub σ) (i.sub σ) := by
  simp only [point, Term.sub, landingSub, offsetSub]

theorem coveredSub (K H j : Term n) (σ : Laver.Arith.Sub n m) :
    (covered K H j).sub σ = covered (K.sub σ) (H.sub σ) (j.sub σ) := by
  simp only [covered, Form.sub, pointSub]

theorem raiseCovered (h : Proof Γ (covered K H j)) :
    Proof (raiseCtx Γ) (covered K.lift H.lift j.lift) := shiftLess h

theorem pointZero (H i : Term n) :
    Proof Γ (.eq (point H (num 0) i) (landing H i)) :=
  tr (addL (landing H i) (.base (.mul0 (stride H H)))) (.base (.add0 _))

theorem pointNext (H j i : Term n) :
    Proof Γ (.eq (point H (Laver.Arith.next j) i) (add (point H j i) (stride H H))) :=
  tr (addL (landing H i) (.base (.mulS (stride H H) j))) (sym (assoc _ _ _))

theorem pointSum (H j t i : Term n) :
    Proof Γ (.eq (point H (add j t) i) (add (point H j i) (offset H t))) :=
  tr (addL (landing H i) (mulAdd (stride H H) j t)) (sym (assoc _ _ _))

theorem pointFloor (H j i : Term n) :
    Proof Γ (.neg (.lt (point H j i) (Laver.Arith.next H))) :=
  .negI (Step.tailLess (leftLt (addSwap (offset H j) (landing H i)) (.here _ _)))
    (landingFloor H i)

theorem beforeRight {x y z w : Term n} (h : Proof Γ (.neg (.lt y x)))
    (l : Proof Γ (.lt (add y z) w)) : Proof Γ (.lt (add x z) w) := by
  let p := Form.eq y.lift (add x.lift (var 0))
  apply Proof.exE (p := p) ((gapOfNot x y).closed.mp h)
  simp only [Form.lift, Form.sub, Term.sub, shiftEq]
  have e := tr (addR z.lift (tr (Proof.here p (raiseCtx Γ)) (addSwap x.lift (var 0))))
    (assoc (var 0) x.lift z.lift)
  exact Step.tailLess (leftLt (sym e) ((shiftLess l).more p))

theorem pointBound (r : Proof Γ (covered K H j)) (l : Proof Γ (.lt i (Laver.Arith.next H))) :
    Proof Γ (.lt (point H j i) K) :=
  beforeRight (z := offset H j) (landingMono H (notBack l)) r

theorem coveredPrev (r : Proof Γ (covered K H (Laver.Arith.next j))) :
    Proof Γ (covered K H j) :=
  ltTrans (Block.afterAdd (point H j H) (stridePos H H)) (leftLt (sym (pointNext H j H)) r)

theorem coveredRoom (r : Proof Γ (covered K H j)) : Proof Γ (room K H) :=
  roomFrom (Step.tailLess (leftLt (addSwap (offset H j) (landing H H)) r))

end LTF.D.Internal.Exact
