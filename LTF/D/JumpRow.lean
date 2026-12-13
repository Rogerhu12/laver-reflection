import LTF.D.OrbitPowers

/-! A partial jump acts by a different power at every prefix index
and by the last of these powers on the entire remaining orbit.
All bounds are on indices of the one finite orbit coded by B. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num add mul)
open LTF.D.Internal.Coordinates (actionSub)
variable {n m : Nat} {Γ : Context n} {K s M B H i j a x y : Term n}

def width (H i : Term n) : Term n := mul (Laver.Arith.next H) (two i)

theorem widthSub (H i : Term n) (σ : Laver.Arith.Sub n m) :
    (width H i).sub σ = width (H.sub σ) (i.sub σ) := by rfl

theorem widthZero (H : Term n) : Proof Γ (.eq (width H (num 0)) (Laver.Arith.next H)) :=
  tr (mulL (Laver.Arith.next H) (.base (.pow0 (num 2)))) (mulOneRight _)

theorem widthPos (H i : Term n) : Proof Γ (.lt (num 0) (width H i)) :=
  Block.posMul (Step.positiveSucc H) (powPos i)

theorem widthDouble (H i : Term n) :
    Proof Γ (.eq (width H (Laver.Arith.next i)) (add (width H i) (width H i))) :=
  tr (mulL (Laver.Arith.next H) (sym (Step.twicePow i)))
    (mulAdd (Laver.Arith.next H) (two i) (two i))

def jumpPoint (K s M B H j a : Term n) : Form n :=
  .all (.all (.imp (runInput K.lift.lift s.lift.lift B.lift.lift j.lift.lift
    (width H.lift.lift j.lift.lift) j.lift.lift (var 1) (var 0))
    (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0))))

def jumpLow (K s M B H i a : Term n) : Form n :=
  below (Laver.Arith.next i)
    (jumpPoint K.lift s.lift M.lift B.lift H.lift (var 0) a.lift)

def jumpRow (K s M B H i a : Term n) : Form n :=
  .and (.lt a (two s))
    (.and (shifts K s M B i (width H i) a) (jumpLow K s M B H i a))

def hasJump (K s M B H i : Term n) : Form n :=
  .ex (jumpRow K.lift s.lift M.lift B.lift H.lift i.lift (var 0))

theorem jumpPointSub (K s M B H j a : Term n) (σ : Laver.Arith.Sub n m) :
    (jumpPoint K s M B H j a).sub σ =
      jumpPoint (K.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (H.sub σ) (j.sub σ) (a.sub σ) := by
  simp only [jumpPoint, Form.sub, runInputSub, actionSub, widthSub, upTerm, Term.sub] <;> rfl

theorem jumpLowSub (K s M B H i a : Term n) (σ : Laver.Arith.Sub n m) :
    (jumpLow K s M B H i a).sub σ =
      jumpLow (K.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (H.sub σ) (i.sub σ) (a.sub σ) := by
  simp only [jumpLow, below, Form.sub, jumpPointSub, upTerm, Term.sub, Laver.Arith.next] <;> rfl

theorem jumpRowSub (K s M B H i a : Term n) (σ : Laver.Arith.Sub n m) :
    (jumpRow K s M B H i a).sub σ =
      jumpRow (K.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (H.sub σ) (i.sub σ) (a.sub σ) := by
  simp only [jumpRow, Form.and, Form.sub, shiftsSub, widthSub, jumpLowSub, two, Term.sub]

theorem hasJumpSub (K s M B H i : Term n) (σ : Laver.Arith.Sub n m) :
    (hasJump K s M B H i).sub σ =
      hasJump (K.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (H.sub σ) (i.sub σ) := by
  simp only [hasJump, Form.ex, Form.sub, jumpRowSub, Term.sub, upTerm] <;> rfl

theorem hasJumpLift (K s M B H i : Term n) :
    (hasJump K s M B H i).lift = hasJump K.lift s.lift M.lift B.lift H.lift i.lift := by
  simp only [Form.lift, hasJumpSub, shiftEq]

theorem raiseJumpRow (h : Proof Γ (jumpRow K s M B H i a)) :
    Proof (raiseCtx Γ) (jumpRow K.lift s.lift M.lift B.lift H.lift i.lift a.lift) := by
  have k := shiftProof h
  simp only [Form.lift, jumpRowSub, shiftEq] at k
  exact k

theorem jumpLowAt (h : Proof Γ (jumpLow K s M B H i a)) (b : Proof Γ (.lt j (Laver.Arith.next i)))
    (r : Proof Γ (.lt (add j (width H j)) (Laver.Arith.next K)))
    (x₀ : Proof Γ (readF s B j x)) (y₀ : Proof Γ (readF s B (add j (width H j)) y)) :
    Proof Γ (actionF s M a x y) := by
  have k := specializeBelow h b
  simp only [Form.inst, jumpPointSub, Term.sub, unplug] at k
  change Proof Γ (jumpPoint K s M B H j a) at k
  have l := k.spec x
  simp only [Form.inst, Form.sub, runInputSub, actionSub, widthSub, Term.sub, upTerm, unplug] at l
  change Proof Γ (.all (.imp (runInput K.lift s.lift B.lift j.lift
    (width H.lift j.lift) j.lift x.lift (var 0))
    (actionF s.lift M.lift a.lift x.lift (var 0)))) at l
  have v := l.spec y
  simp only [Form.inst, Form.sub, runInputSub, actionSub, widthSub, Term.sub, unplug] at v
  exact v.mp (.pair (irreflexive j) (.pair r (.pair x₀ y₀)))

theorem jumpPointOfShift (h : Proof Γ (shifts K s M B i (width H i) a)) :
    Proof Γ (jumpPoint K s M B H i a) := by
  let p := runInput K.lift.lift s.lift.lift B.lift.lift i.lift.lift
    (width H.lift.lift i.lift.lift) i.lift.lift (var 1) (var 0)
  have w := Proof.here p (raiseCtx (raiseCtx Γ))
  exact .gen (.gen (.intro (shiftAt ((raiseShifts (raiseShifts h)).more p)
    w.fst w.snd.fst w.snd.snd.fst w.snd.snd.snd)))

theorem finishJumpRow (ha : Proof Γ (.lt a (two s)))
    (h : Proof Γ (shifts K s M B i (width H i) a))
    (l : Proof Γ (below i (jumpPoint K.lift s.lift M.lift B.lift H.lift (var 0) a.lift))) :
    Proof Γ (jumpRow K s M B H i a) := by
  refine .pair ha (.pair h (Path.nextBelow i _ l ?_))
  simp only [Form.inst, jumpPointSub, Term.sub, unplug]
  exact jumpPointOfShift h

end LTF.D.Internal.Exact
