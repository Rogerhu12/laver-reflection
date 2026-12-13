import LTF.D.EarlyZero
import LTF.D.Reach

/-! Internal bounded minimization of a positive zero in a table row.
The minimization argument uses no recursion or uniqueness assumption on the row. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)

variable {n m : Nat} {Γ : Context n} {d M a p u : Term n}

def zeroFree (d M a p : Term n) : Form n :=
  below p (.imp (.lt (num 0) (var 0)) (.neg (C d.lift M.lift a.lift (var 0) (num 0))))

def leastZero (d M a p : Term n) : Form n :=
  .and (.lt (num 0) p) (.and (.lt p d) (.and (C d M a p (num 0)) (zeroFree d M a p)))

theorem zeroFreeSub (d M a p : Term n) (σ : Laver.Arith.Sub n m) :
    (zeroFree d M a p).sub σ =
      zeroFree (d.sub σ) (M.sub σ) (a.sub σ) (p.sub σ) := by
  simp only [zeroFree, below, Form.sub, entrySub, Term.sub, upTerm] <;> rfl

theorem leastZeroSub (d M a p : Term n) (σ : Laver.Arith.Sub n m) :
    (leastZero d M a p).sub σ =
      leastZero (d.sub σ) (M.sub σ) (a.sub σ) (p.sub σ) := by
  simp only [leastZero, Form.and, Form.sub, zeroFreeSub, entrySub, Term.sub]

theorem leastZeroLift (d M a p : Term n) :
    (leastZero d M a p).lift = leastZero d.lift M.lift a.lift p.lift := by
  simp only [Form.lift, leastZeroSub, shiftEq]

theorem hasLeastZeroLift (d M a : Term n) :
    (Form.ex (leastZero d.lift M.lift a.lift (var 0))).lift =
      .ex (leastZero d.lift.lift M.lift.lift a.lift.lift (var 0)) := by
  simp only [Form.lift, Form.ex, Form.sub, leastZeroSub, Term.sub, upTerm, shiftEq] <;> rfl

theorem zeroFreeAt (k : Proof Γ (zeroFree d M a p)) (pos : Proof Γ (.lt (num 0) u))
    (b : Proof Γ (.lt u p)) : Proof Γ (.neg (C d M a u (num 0))) := by
  have h := specializeBelow k b
  simp only [Form.inst, Form.sub, entrySub, Term.sub, unplug] at h
  exact h.mp pos

theorem extendZeroFree (k : Proof Γ (zeroFree d M a p))
    (e : Proof Γ (.imp (.lt (num 0) p) (.neg (C d M a p (num 0))))) :
    Proof Γ (zeroFree d M a (Laver.Arith.next p)) := by
  apply Path.nextBelow p (.imp (.lt (num 0) (var 0))
    (.neg (C d.lift M.lift a.lift (var 0) (num 0)))) k
  simp only [Form.inst, Form.sub, entrySub, Term.sub, unplug]
  exact e

theorem leastZeroAtChange (b : Proof Γ (.lt p d)) (k : Proof Γ (zeroFree d M a p))
    (e : Proof Γ (.neg (zeroFree d M a (Laver.Arith.next p)))) :
    Proof Γ (leastZero d M a p) := by
  let hit := Form.and (.lt (num 0) p) (C d M a p (num 0))
  have z : Proof Γ hit := by
    apply Proof.reductio (q := zeroFree d M a (Laver.Arith.next p))
    · apply extendZeroFree (k.more _)
      apply Proof.intro
      apply Proof.negI (q := hit)
      · exact .pair ((Proof.here _ _).more _) (.here _ _)
      · exact ((Proof.here (.neg hit) Γ).more _).more _
    · exact e.more _
  exact .pair z.fst (.pair b (.pair z.snd k))

theorem minZero (hu : Proof Γ (.lt (num 0) u)) (lt : Proof Γ (.lt u d))
    (z : Proof Γ (C d M a u (num 0))) :
    Proof Γ (.ex (leastZero d.lift M.lift a.lift (var 0))) := by
  let r := zeroFree d.lift M.lift a.lift (var 0)
  have start : Proof Γ (r.inst (num 0)) := by
    simp only [r, Form.inst, zeroFreeSub, Term.sub, unplug]
    exact Path.noHops _
  have stop : Proof Γ (.neg (r.inst d)) := by
    simp only [r, Form.inst, zeroFreeSub, Term.sub, unplug]
    exact .negI (z.more _) (zeroFreeAt (.here _ _) (hu.more _) (lt.more _))
  have h := ((boundary d r).closed.mp start).mp stop
  apply Proof.exE (p := changeAt d r) h
  have k := Proof.here (changeAt d r) (raiseCtx Γ)
  have e := k.snd.snd
  simp only [r, zeroFreeSub, Term.sub, skeep] at e
  rw [hasLeastZeroLift]
  apply Proof.exI (var 0)
  simp only [Form.inst, leastZeroSub, Term.sub, unplug]
  exact leastZeroAtChange k.fst k.snd.fst e

theorem minZeroOfActive (f : Proof Γ (active d M a)) (ha : Proof Γ (.lt (num 0) a)) :
    Proof Γ (.ex (leastZero d.lift M.lift a.lift (var 0))) := by
  let r := Form.and (.lt (num 0) (var 0)) (.and (.lt (var 0) d.lift)
    (C d.lift M.lift a.lift (var 0) (num 0)))
  apply Proof.exE (p := r) (earlyZero f ha)
  have k := Proof.here r (raiseCtx Γ)
  rw [hasLeastZeroLift]
  exact minZero k.fst k.snd.fst k.snd.snd

end LTF.D.Internal.Step
