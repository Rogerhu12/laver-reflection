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

theorem usableSub {m : Nat} (len H s M B X : Term n) (σ : Laver.Arith.Sub n m) :
    (Supply.usable len H s M B X).sub σ =
      Supply.usable (len.sub σ) (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (X.sub σ) := by
  simp only [Supply.usable, below, Form.ex, Form.and, Form.sub, Block.readSub, columnSub,
    Coordinates.edgeSub, Supply.radix, Laver.Arith.next, Term.sub, upTerm] <;> rfl

theorem movedSub {m : Nat} (H s M P U V : Term n) (σ : Laver.Arith.Sub n m) :
    (Supply.moved H s M P U V).sub σ =
      Supply.moved (H.sub σ) (s.sub σ) (M.sub σ) (P.sub σ) (U.sub σ) (V.sub σ) := by
  simp only [Supply.moved, Form.and, Form.sub, Coordinates.edgeSub, below,
    Coordinates.hitSub, Laver.Arith.next, Term.sub, upTerm] <;> rfl

theorem chainSub {m : Nat} (len H s M P X : Term n) (σ : Laver.Arith.Sub n m) :
    (Supply.chain len H s M P X).sub σ =
      Supply.chain (len.sub σ) (H.sub σ) (s.sub σ) (M.sub σ) (P.sub σ) (X.sub σ) := by
  simp only [Supply.chain, below, Supply.adjacent, Form.ex, Form.and, Form.sub, Block.readSub,
    movedSub, Supply.radix, Laver.Arith.next, Term.sub, upTerm] <;> rfl

theorem trackSpecialize {m : Nat} (k s M B X T P : Term n) (σ : Laver.Arith.Sub n m) :
    (Coordinates.track k s M B X T P).sub σ =
      Coordinates.track (k.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (X.sub σ) (T.sub σ) (P.sub σ) := by
  simp only [Coordinates.track, Form.and, Form.sub, Path.okSub, Block.readSub, columnSub,
    ← Path.orbitEq, Path.walkSub, usableSub, chainSub, Supply.radix, height, Path.penultimate,
    Laver.Arith.next, Term.sub]

theorem stripSpecialize {m : Nat} (H s M L U T : Term n) (σ : Laver.Arith.Sub n m) :
    (Coordinates.strip H s M L U T).sub σ =
      Coordinates.strip (H.sub σ) (s.sub σ) (M.sub σ) (L.sub σ) (U.sub σ) (T.sub σ) := by
  simp only [Coordinates.strip, Form.and, Form.sub, columnSub, Coordinates.edgeSub]

theorem blocksSub (σ : Laver.Arith.Sub 11 n) :
    blocks.sub σ = blockTest (σ 10) (σ 7) (σ 6) (σ 8) (σ 9) (σ 5) (σ 4)
      (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [blocks, blockTest, Form.and, Form.sub, trackSpecialize, stripSpecialize,
    Coordinates.edgeSub, fixedBeforeSub, transportSub, two, height, Path.penultimate,
    Laver.Arith.next, Term.sub]

theorem putBlocks (h : Proof Γ (blockTest k s M B X T P L U R V)) :
    Proof Γ (demand k) := by
  have e : Proof Γ (blocks.sub (fillBlocks k s M B X T P L U R V)) := by
    rw [blocksSub]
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

end LTF.D.Internal.Exact
