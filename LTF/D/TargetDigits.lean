import LTF.D.TargetLink

/-! One collection at radix s^(H+1) stores all targets. A read
of this block supplies the matching rung at the same index. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Block (totalDigits indexed raiseRel)
open LTF.D.Internal.Supply (radix tableOK column)
open LTF.D.Internal.Coordinates (shiftColumn withWitness)

variable {n m : Nat} {Γ : Context n} {K H s M B X len i U : Term n}

def targetRel (H s B : Term n) : Form (n+2) :=
  rung H.lift.lift s.lift.lift B.lift.lift (targetIndex (var 1)) (var 0)

def targets (len H s B X : Term n) : Form n :=
  Full.digitSpec (radix s H) (Laver.Arith.next len) X (targetRel H s B)

def targetRead (H s B X i U : Term n) : Form n :=
  .and (.lt U (radix s H)) (.and (rung H s B (targetIndex i) U) (readF (radix s H) X i U))

theorem targetRelSub (H s B : Term n) (σ : Laver.Arith.Sub n m) :
    (targetRel H s B).sub σ.up.up = targetRel (H.sub σ) (s.sub σ) (B.sub σ) := by
  simp only [targetRel, rungSub, targetIndexSub, Term.sub, upTerm] <;> rfl

theorem targetIndexed (H s B i : Term n) :
    indexed (targetRel H s B) i = rung H.lift s.lift B.lift (targetIndex i.lift) (var 0) := by
  simp only [targetRel, indexed, rungSub, targetIndexSub, Term.sub, upTerm, unplug] <;> rfl

theorem targetsSub (len H s B X : Term n) (σ : Laver.Arith.Sub n m) :
    (targets len H s B X).sub σ = targets (len.sub σ) (H.sub σ)
      (s.sub σ) (B.sub σ) (X.sub σ) := by
  simp only [targets, Full.digitSpecSub, targetRelSub, radix, Laver.Arith.next, Term.sub]

theorem raiseTargets (t : Proof Γ (targets len H s B X)) :
    Proof (raiseCtx Γ) (targets len.lift H.lift s.lift B.lift X.lift) := by
  have k := shiftProof t
  simp only [Form.lift, targetsSub, shiftEq] at k
  exact k

theorem raiseTargetRead (h : Proof Γ (targetRead H s B X i U)) :
    Proof (raiseCtx Γ) (targetRead H.lift s.lift B.lift X.lift i.lift U.lift) :=
  .pair (shiftLess h.fst) (.pair (raiseRung h.snd.fst) (shiftRead h.snd.snd))

theorem targetAt (t : Proof Γ (targets len H s B X)) (b : Proof Γ (.lt i (Laver.Arith.next len))) :
    Proof Γ (.ex (targetRead H.lift s.lift B.lift X.lift i.lift (var 0))) := by
  have k := Full.getDigit (R := targetRel H s B) t b
  rw [targetIndexed] at k
  exact k

theorem totalTargets (f : Proof Γ (tableOK s M)) (u : Proof Γ (column K s B))
    (r : Proof Γ (covered K H (targetIndex len))) :
    Proof Γ (totalDigits (radix s H) (Laver.Arith.next len) (targetRel H s B)) := by
  let b := Form.lt (var 0) (Laver.Arith.next len.lift)
  have h := targetRoom (len := len.lift) ((raiseCovered r).more b) (Proof.here b (raiseCtx Γ))
  let p := rung H.lift.lift s.lift.lift B.lift.lift (targetIndex (var 1)) (var 0)
  have k := Proof.here p (raiseCtx (b :: raiseCtx Γ))
  have v := getRung ((Path.raiseOK f).more b) ((shiftColumn u).more b) h
  exact .gen (.intro (withWitness (p := p) v (.pair k.fst k)))

theorem collectTargets (f : Proof Γ (tableOK s M)) (u : Proof Γ (column K s B))
    (r : Proof Γ (covered K H (targetIndex len))) :
    Proof Γ (.ex (targets len.lift H.lift s.lift B.lift (var 0))) := by
  have h := Full.collectDigits (radix s H) (Laver.Arith.next len) (targetRel H s B)
    (Block.posPow f.fst _) (totalTargets f u r)
  unfold Full.packedDigits at h
  simp only [raiseRel, targetRelSub, shiftEq] at h
  exact h

end LTF.D.Internal.Exact
