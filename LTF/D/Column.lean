import LTF.D.Coordinates

/-! Read coordinates from the actual strict column test. A separately
supplied reading at the same address is identified by digit uniqueness. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (column)

variable {n m : Nat} {Γ : Context n} {H s U i x y : Term n}

def readings (s U i x y : Term n) : Form n :=
  .and (readF s U i x) (.and (readF s U (Laver.Arith.next i) y) (.lt x y))

def second (s U i x : Term n) :=
  Form.ex (readings s.lift U.lift i.lift x.lift (var 0))

def pairAt (s U i : Term n) :=
  Form.ex (second s.lift U.lift i.lift (var 0))

theorem readingsSub (s U i x y : Term n) (σ : Laver.Arith.Sub n m) :
    (readings s U i x y).sub σ =
      readings (s.sub σ) (U.sub σ) (i.sub σ) (x.sub σ) (y.sub σ) := by
  simp only [readings, Form.and, Form.sub, readSub, Term.sub, Laver.Arith.next]

theorem secondSub (s U i x : Term n) (σ : Laver.Arith.Sub n m) :
    (second s U i x).sub σ = second (s.sub σ) (U.sub σ) (i.sub σ) (x.sub σ) := by
  simp only [second, Form.ex, Form.sub, readingsSub, upTerm, Term.sub] <;> rfl

theorem pairSub (s U i : Term n) (σ : Laver.Arith.Sub n m) :
    (pairAt s U i).sub σ = pairAt (s.sub σ) (U.sub σ) (i.sub σ) := by
  simp only [pairAt, Form.ex, Form.sub, secondSub, upTerm, Term.sub] <;> rfl

theorem columnEq (H s U : Term n) :
    column H s U = below H (pairAt s.lift U.lift (var 0)) := by rfl

theorem shiftColumn (h : Proof Γ (column H s U)) :
    Proof (raiseCtx Γ) (column H.lift s.lift U.lift) := by
  have k := shiftProof h
  rw [columnEq] at k ⊢
  simp only [Form.lift, below, Form.sub, pairSub, upTerm, Term.sub, shiftEq] at k
  exact k

theorem readPair (h : Proof Γ (column H s U)) (hi : Proof Γ (.lt i H)) :
    Proof Γ (pairAt s U i) := by
  rw [columnEq] at h
  have k := specializeBelow h hi
  simp only [Form.inst, pairSub, Term.sub, unplug] at k
  exact k

theorem forgetSecond (k : Proof Γ (second s U i x)) : Proof Γ (readF s U i x) := by
  apply Proof.exE k
  rw [readLift]
  exact .fst (.here _ _)

theorem withWitness {p q : Form (n+1)} (h : Proof Γ (.ex p))
    (k : Proof (p :: raiseCtx Γ) q) : Proof Γ (.ex q) :=
  .exE h (repack k)

def atDigit (s U i : Term n) := Form.ex (readF s.lift U.lift i.lift (var 0))

theorem readAt (h : Proof Γ (column H s U)) (hi : Proof Γ (.lt i H)) :
    Proof Γ (atDigit s U i) := by
  apply withWitness (readPair h hi)
  exact forgetSecond (i := i.lift) (x := var 0) (.here _ _)

theorem nextAt (h : Proof Γ (column H s U)) (hi : Proof Γ (.lt i H))
    (r : Proof Γ (readF s U i x)) : Proof Γ (second s U i x) := by
  let p := second s.lift U.lift i.lift (var 0)
  apply Proof.exE (p := p) (readPair h hi)
  have k := Proof.here p (raiseCtx Γ)
  have e := functionalRead _ _ _ _ _ (forgetSecond k) ((shiftRead r).more p)
  have u := Proof.replace (second s.lift.lift U.lift.lift i.lift.lift (var 0)) e
  simp only [Form.inst, secondSub, Term.sub, unplug] at u
  simp only [Form.lift, secondSub, shiftEq]
  exact u k

theorem adjacentLt (h : Proof Γ (column H s U)) (hi : Proof Γ (.lt i H))
    (r : Proof Γ (readF s U i x)) (t : Proof Γ (readF s U (Laver.Arith.next i) y)) :
    Proof Γ (.lt x y) := by
  let p := readings s.lift U.lift i.lift x.lift (var 0)
  apply Proof.exE (p := p) (nextAt h hi r)
  have k := Proof.here p (raiseCtx Γ)
  have e := functionalRead _ _ _ _ _ k.snd.fst ((shiftRead t).more p)
  simp only [Form.lift, Form.sub, shiftEq]
  exact rightLt k.snd.snd e

end LTF.D.Internal.Coordinates
