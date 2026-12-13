import LTF.D.TrialBands
import LTF.D.RecoverBlocks

/-! Introduce the ten variables of the existing block formula.
The sole surviving parameter is the length minus one. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Coordinates (blocks blockAtLength blockTest)
open LTF.D.Internal.Path (height)

variable {n : Nat} {Γ : Context n} {k K s M B J L U R V T P X : Term n}

def demand (k : Term n) : Form n := blockAtLength.sub (fun _ => k)

theorem demandLift (k : Term n) : (demand k).lift = demand k.lift := by
  simp only [demand, Form.lift, Supply.composed, shiftEq]

def fillBlocks (k s M B X T P L U R V : Term n) : Laver.Arith.Sub 11 n := fun i =>
  match i.val with
  | 0 => V
  | 1 => R
  | 2 => U
  | 3 => L
  | 4 => P
  | 5 => T
  | 6 => M
  | 7 => s
  | 8 => B
  | 9 => X
  | _ => k

theorem fillLength (k s M B X T P L U R V : Term n) :
    Supply.drop 1 10 (fillBlocks k s M B X T P L U R V) = fun _ => k := by
  funext i
  have h : i = 0 := Fin.ext (by omega)
  subst i
  rfl

/- Under the binders of an edge, witnessesF uses a shifted fixedRow.
The slots agree, but for arbitrary terms that shift must be commuted
through substitution using Coordinates.edgeSub. -/
section Substitution
variable {m : Nat}
open LTF.D.Internal.Coordinates (track strip transport edgeSub hitSub columnEq pairSub)
open LTF.D.Internal.Supply (column orbit usable chain adjacent moved radix)
open LTF.D.Internal.Block (readSub)

private theorem columnSubst (H s U : Term n) (σ : Laver.Arith.Sub n m) :
    (column H s U).sub σ = column (H.sub σ) (s.sub σ) (U.sub σ) := by
  simp only [columnEq, below, Form.sub, pairSub, upTerm, Term.sub] <;> rfl

private theorem orbitSubst (H s M B : Term n) (σ : Laver.Arith.Sub n m) :
    (orbit H s M B).sub σ = orbit (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) := by
  rw [← Path.orbitEq, ← Path.orbitEq, Path.walkSub]

private theorem usableSubst (len H s M B X : Term n) (σ : Laver.Arith.Sub n m) :
    (usable len H s M B X).sub σ = usable (len.sub σ) (H.sub σ) (s.sub σ)
      (M.sub σ) (B.sub σ) (X.sub σ) := by
  simp only [usable, below, Form.ex, Form.and, Form.sub, readSub, columnSubst,
    edgeSub, radix, Laver.Arith.next, upTerm, Term.sub] <;> rfl

private theorem chainSubst (len H s M P X : Term n) (σ : Laver.Arith.Sub n m) :
    (chain len H s M P X).sub σ = chain (len.sub σ) (H.sub σ) (s.sub σ)
      (M.sub σ) (P.sub σ) (X.sub σ) := by
  simp only [chain, below, adjacent, moved, Form.ex, Form.and, Form.sub, readSub,
    edgeSub, hitSub, radix, Laver.Arith.next, upTerm, Term.sub] <;> rfl

private theorem trackSubst (k s M B X T P : Term n) (σ : Laver.Arith.Sub n m) :
    (track k s M B X T P).sub σ = track (k.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (X.sub σ) (T.sub σ) (P.sub σ) := by
  simp only [track, Form.and, Form.sub, Path.okSub, readSub, columnSubst,
    orbitSubst, usableSubst, chainSubst, height, Path.penultimate, radix,
    Laver.Arith.next, Term.sub] <;> rfl

private theorem stripSubst (H s M L U T : Term n) (σ : Laver.Arith.Sub n m) :
    (strip H s M L U T).sub σ = strip (H.sub σ) (s.sub σ) (M.sub σ)
      (L.sub σ) (U.sub σ) (T.sub σ) := by
  simp only [strip, Form.and, Form.sub, edgeSub, columnSubst]

private theorem transportSubst (H s M P U V : Term n) (σ : Laver.Arith.Sub n m) :
    (transport H s M P U V).sub σ = transport (H.sub σ) (s.sub σ) (M.sub σ)
      (P.sub σ) (U.sub σ) (V.sub σ) := by
  simp only [transport, below, Form.sub, hitSub, Laver.Arith.next, upTerm, Term.sub] <;> rfl

theorem blockTestSub (k s M B X T P L U R V : Term n) (σ : Laver.Arith.Sub n m) :
    (blockTest k s M B X T P L U R V).sub σ =
      blockTest (k.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (X.sub σ)
        (T.sub σ) (P.sub σ) (L.sub σ) (U.sub σ) (R.sub σ) (V.sub σ) := by
  simp only [blockTest, Form.and, Form.sub, trackSubst, stripSubst, edgeSub,
    fixedBeforeSub, transportSubst, two, height, Path.penultimate, Laver.Arith.next,
    Term.sub] <;> rfl

theorem fillTest (k s M B X T P L U R V : Term n) :
    blocks.sub (fillBlocks k s M B X T P L U R V) = blockTest k s M B X T P L U R V := by
  rw [blocks, blockTestSub] <;> rfl

end Substitution

theorem putBlocks (h : Proof Γ (blockTest k s M B X T P L U R V)) :
    Proof Γ (demand k) := by
  have e : Proof Γ (blocks.sub (fillBlocks k s M B X T P L U R V)) := by
    rw [fillTest]
    exact h
  have t := Supply.introduce 1 10 blocks (fillBlocks k s M B X T P L U R V) e
  rw [fillLength] at t
  exact t

theorem LadderData.fromTargets (d : LadderData Γ K (height k) s M B J)
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k))))
    (b : Bands Γ (height k) s B L U R V)
    (p : Proof Γ (fourRow K (height k) s M B L P))
    (t : Proof Γ (targets (Laver.Arith.next k) (height k) s B X)) :
    Proof Γ (demand k) := by
  let a := targetRead (height k.lift) s.lift B.lift X.lift (num 0) (var 0)
  apply Proof.exE (p := a) (targetAt (i := num 0) t (zeroBound (Laver.Arith.next k)))
  rw [demandLift]
  exact putBlocks ((d.up.more a).verify (k := k.lift) ((raiseCovered r).more a)
    (b.under a) ((raiseFourRow p).more a) ((raiseTargets t).more a) (Proof.here a _))

theorem LadderData.fromP (d : LadderData Γ K (height k) s M B J)
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k))))
    (b : Bands Γ (height k) s B L U R V)
    (p : Proof Γ (fourRow K (height k) s M B L P)) : Proof Γ (demand k) := by
  let a := targets (Laver.Arith.next k.lift) (height k.lift) s.lift B.lift (var 0)
  apply Proof.exE (p := a) (collectTargets d.table d.col r)
  rw [demandLift]
  exact (d.up.more a).fromTargets (k := k.lift) ((raiseCovered r).more a)
    (b.under a) ((raiseFourRow p).more a) (Proof.here a _)

theorem LadderData.fromBands (d : LadderData Γ K (height k) s M B J)
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k))))
    (b : Bands Γ (height k) s B L U R V) : Proof Γ (demand k) := by
  let a := fourRow K.lift (height k.lift) s.lift M.lift B.lift L.lift (var 0)
  apply Proof.exE (p := a) (d.chooseP b.first)
  rw [demandLift]
  exact (d.up.more a).fromP (k := k.lift) ((raiseCovered r).more a) (b.under a) (Proof.here a _)

#print axioms fillTest
#print axioms putBlocks
end LTF.D.Internal.Exact
