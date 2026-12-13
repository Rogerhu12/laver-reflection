import LTF.D.ZeroArithmetic

/-! An interior zero together with a power of two dividing its column. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)
variable {n m : Nat} {Γ : Context n} {d M a p t : Term n}

def witnessAt (d M a t p : Term n) : Form n :=
  .and (.lt (num 0) p) (.and (.lt p d)
    (.and (C d M a p (num 0)) (dividesF (two t) p)))

def hasZero (d M a t : Term n) : Form n :=
  .ex (witnessAt d.lift M.lift a.lift t.lift (var 0))

theorem witnessAtSub (d M a t p : Term n) (σ : Laver.Arith.Sub n m) :
    (witnessAt d M a t p).sub σ =
      witnessAt (d.sub σ) (M.sub σ) (a.sub σ) (t.sub σ) (p.sub σ) := by
  simp only [witnessAt, Form.and, Form.sub, entrySub, dividesF, Form.ex, Term.sub,
    two, upTerm] <;> rfl

theorem hasZeroSub (d M a t : Term n) (σ : Laver.Arith.Sub n m) :
    (hasZero d M a t).sub σ =
      hasZero (d.sub σ) (M.sub σ) (a.sub σ) (t.sub σ) := by
  simp only [hasZero, Form.ex, Form.sub, witnessAtSub, Term.sub, upTerm] <;> rfl

theorem hasZeroLift (d M a t : Term n) :
    (hasZero d M a t).lift = hasZero d.lift M.lift a.lift t.lift := by
  simp only [Form.lift, hasZeroSub, shiftEq]

theorem raiseAt (h : Proof Γ (witnessAt d M a t p)) :
    Proof (raiseCtx Γ) (witnessAt d.lift M.lift a.lift t.lift p.lift) := by
  have k := shiftProof h
  simp only [Form.lift, witnessAtSub, shiftEq] at k
  exact k

theorem raiseDvd {x y : Term n} (h : Proof Γ (dividesF x y)) :
    Proof (raiseCtx Γ) (dividesF x.lift y.lift) := by
  rw [← divLift]
  exact shiftProof h

theorem chooseZero (h : Proof Γ (witnessAt d M a t p)) : Proof Γ (hasZero d M a t) := by
  apply Proof.exI p
  simp only [Form.inst, witnessAtSub, Term.sub, unplug]
  exact h

theorem impossibleZero (s M a : Term n) :
    Proof Γ (.neg (hasZero (two s) M a s)) := by
  let r := witnessAt (two s.lift) M.lift a.lift s.lift (var 0)
  have u := Proof.here r (raiseCtx Γ)
  have k := ((excludeDivisor (two s.lift) (var 0)).closed.mp u.snd.fst).mp (positiveNe u.fst)
  have j : Proof Γ (.all (.neg r)) := .gen (.negI u.snd.snd.snd k)
  exact .negI (j.more _) (.here _ _)

end LTF.D.Internal.Step
