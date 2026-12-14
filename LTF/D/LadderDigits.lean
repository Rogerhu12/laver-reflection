import LTF.D.LadderIndex

/-! Sample the orbit inside PA, with a single full-radix code
for all coordinates of each column. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Coordinates (readAt shiftColumn withWitness reindex)
open LTF.D.Internal.Block (readSub indexed raiseRel totalDigits)

variable {n m : Nat} {Γ : Context n} {K H s M B U i j x : Term n}

def pointRel (H s B j : Term n) : Form (n+2) :=
  readF s.lift.lift B.lift.lift (point H.lift.lift j.lift.lift (var 1)) (var 0)

def rung (H s B j U : Term n) : Form n :=
  Full.digitSpec s (Laver.Arith.next H) U (pointRel H s B j)

def location (H s B j U i x : Term n) : Form n :=
  .and (.lt x s) (.and (readF s B (point H j i) x) (readF s U i x))

theorem pointRelSub (H s B j : Term n) (σ : Laver.Arith.Sub n m) :
    (pointRel H s B j).sub σ.up.up = pointRel (H.sub σ) (s.sub σ) (B.sub σ) (j.sub σ) := by
  simp only [pointRel, readSub, pointSub, upTerm, Term.sub] <;> rfl

theorem pointIndexed (H s B j i : Term n) :
    indexed (pointRel H s B j) i = readF s.lift B.lift (point H.lift j.lift i.lift) (var 0) := by
  simp only [indexed, pointRel, readSub, pointSub, Term.sub, upTerm, unplug] <;> rfl

theorem rungSub (H s B j U : Term n) (σ : Laver.Arith.Sub n m) :
    (rung H s B j U).sub σ = rung (H.sub σ) (s.sub σ) (B.sub σ) (j.sub σ) (U.sub σ) := by
  simp only [rung, Full.digitSpecSub, pointRelSub, Laver.Arith.next, Term.sub]

theorem raiseRung (h : Proof Γ (rung H s B j U)) :
    Proof (raiseCtx Γ) (rung H.lift s.lift B.lift j.lift U.lift) := by
  have k := shiftProof h
  simp only [Form.lift, rungSub, shiftEq] at k
  exact k

theorem raiseLocation (h : Proof Γ (location H s B j U i x)) :
    Proof (raiseCtx Γ) (location H.lift s.lift B.lift j.lift U.lift i.lift x.lift) :=
  .pair (shiftLess h.fst) (.pair (shiftRead h.snd.fst) (shiftRead h.snd.snd))

theorem rungRead (u : Proof Γ (rung H s B j U)) (l : Proof Γ (.lt i (Laver.Arith.next H))) :
    Proof Γ (.ex (location H.lift s.lift B.lift j.lift U.lift i.lift (var 0))) := by
  have k := Full.getDigit (R := pointRel H s B j) u l
  rw [pointIndexed] at k
  exact k

theorem pointTotal (u : Proof Γ (column K s B)) (r : Proof Γ (covered K H j)) :
    Proof Γ (totalDigits s (Laver.Arith.next H) (pointRel H s B j)) := by
  let b := Form.lt (var 0) (Laver.Arith.next H.lift)
  have h := pointBound ((raiseCovered r).more b) (Proof.here b (raiseCtx Γ))
  let p := readF s.lift.lift B.lift.lift (point H.lift.lift j.lift.lift (var 1)) (var 0)
  have k := Proof.here p (raiseCtx (b :: raiseCtx Γ))
  have w := k
  unfold p at w
  rw [digitSplit] at w
  exact .gen (.intro (withWitness (p := p) (readAt ((shiftColumn u).more b) h) (.pair w.fst k)))

theorem getRung (f : Proof Γ (tableOK s M)) (u : Proof Γ (column K s B))
    (r : Proof Γ (covered K H j)) :
    Proof Γ (.ex (rung H.lift s.lift B.lift j.lift (var 0))) := by
  have h := Full.collectDigits s (Laver.Arith.next H) (pointRel H s B j) f.fst (pointTotal u r)
  unfold Full.packedDigits at h
  simp only [raiseRel, pointRelSub, shiftEq] at h
  exact h

theorem rungStart (u : Proof Γ (rung H s B (num 0) U)) : Proof Γ (sampled H s B U) := by
  let b := Form.lt (var 0) (Laver.Arith.next H.lift)
  let p := location H.lift.lift s.lift.lift B.lift.lift (num 0) U.lift.lift (var 1) (var 0)
  have k := Proof.here p (raiseCtx (b :: raiseCtx Γ))
  have v := reindex k.snd.fst (pointZero H.lift.lift (var 1))
  have h := rungRead ((raiseRung u).more b) (Proof.here b (raiseCtx Γ))
  exact .pair u.fst (.gen (.intro (withWitness (p := p) h (.pair k.fst (.pair v k.snd.snd)))))

end LTF.D.Internal.Exact
