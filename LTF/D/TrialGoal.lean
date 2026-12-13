import LTF.D.PathPack
import LTF.D.RecoverBlocks

/-! Insert the ten simultaneous witnesses into the original block
matrix. The only external parameter is the arithmetic length index.
The code X is taken from the path itself, with its prescribed first
column T and the row P used on the two bands. -/
namespace LTF.D.Internal.Exact.Sync

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (tableOK column edge)
open LTF.D.Internal.Coordinates (blockTest track strip fixedBefore transport edgeSub)
open LTF.D.Internal.Path (height)

variable {n m : Nat} {Γ : Context n} {s M B T P W L U R V : Term n}

def goal (k : Term n) : Form n :=
  Coordinates.blockAtLength.sub (fun _ => k)

theorem goalSub (k : Term n) (σ : Laver.Arith.Sub n m) :
    (goal k).sub σ = goal (k.sub σ) :=
  Supply.composed Coordinates.blockAtLength (fun _ => k) σ

theorem goalLift (k : Term n) : (goal k).lift = goal k.lift := by
  rw [Form.lift, goalSub, shiftEq]

theorem goalEq : goal (var 0 : Term 1) = Coordinates.blockAtLength := by
  have e : (fun _ : Fin 1 => (var 0 : Term 1)) = Supply.raise 1 0 := by
    funext i
    have h : i = 0 := Fin.ext (by omega)
    subst i
    rfl
  unfold goal
  rw [e]
  exact Supply.identitySub _

theorem stripSub (H s M L U T : Term n) (σ : Laver.Arith.Sub n m) :
    (strip H s M L U T).sub σ = strip (H.sub σ) (s.sub σ) (M.sub σ)
      (L.sub σ) (U.sub σ) (T.sub σ) := by
  simp only [strip, Form.and, Form.sub, PathPack.columnSub, edgeSub]

theorem fixedBeforeSub (s M P L : Term n) (σ : Laver.Arith.Sub n m) :
    (fixedBefore s M P L).sub σ = fixedBefore (s.sub σ) (M.sub σ) (P.sub σ) (L.sub σ) := by
  simp only [fixedBefore, Form.sub, Block.readSub, fixesSub, Term.sub, upTerm] <;> rfl

theorem trackSub (k s M B X T P : Term n) (σ : Laver.Arith.Sub n m) :
    (track k s M B X T P).sub σ = track (k.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (X.sub σ) (T.sub σ) (P.sub σ) := by
  simp only [track, Form.and, Form.sub, Path.okSub, Block.readSub, PathPack.columnSub,
    ← Path.orbitEq, Path.walkSub, PathPack.usableSub, PathPack.chainSub,
    Supply.radix, height, Path.penultimate, Laver.Arith.next, Term.sub]

theorem blockTestSub (k s M B X T P L U R V : Term n) (σ : Laver.Arith.Sub n m) :
    (blockTest k s M B X T P L U R V).sub σ = blockTest (k.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (X.sub σ) (T.sub σ) (P.sub σ) (L.sub σ) (U.sub σ) (R.sub σ) (V.sub σ) := by
  simp only [blockTest, Form.and, Form.sub, trackSub, stripSub, edgeSub, fixedBeforeSub,
    transportSub, two, height, Path.penultimate, Laver.Arith.next, Term.sub]

private def assignBlocks (k s M B X T P L U R V : Term n) : Laver.Arith.Sub 11 n :=
  fun i => match i.val with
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

private theorem fillBlocks (k s M B X T P L U R V : Term n) :
    Coordinates.blocks.sub (assignBlocks k s M B X T P L U R V) =
      blockTest k s M B X T P L U R V := by
  rw [Coordinates.blocks, blockTestSub] <;> rfl

private theorem remainingLength (k s M B X T P L U R V : Term n) :
    Supply.drop 1 10 (assignBlocks k s M B X T P L U R V) = fun _ => k := by
  funext i
  have h : i = 0 := Fin.ext (by omega)
  subst i
  rfl

theorem goalIntro (k s M B X T P L U R V : Term n)
    (h : Proof Γ (Coordinates.blockTest k s M B X T P L U R V)) : Proof Γ (goal k) := by
  rw [← fillBlocks] at h
  have t := Supply.introduce 1 10 Coordinates.blocks (assignBlocks k s M B X T P L U R V) h
  rw [remainingLength] at t
  exact t

theorem goalTrack (k : Term n) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column (Path.height k) s B))
    (w : Proof Γ (Path.walk s B s M (Path.height k)))
    (path : Proof Γ (PathPack.ends (Laver.Arith.next k) (Path.height k) s M B P T W))
    (left : Proof Γ (Coordinates.strip (Path.height k) s M L U T))
    (right : Proof Γ (Coordinates.strip (Path.height k) s M R V T))
    (e : Proof Γ (edge (Path.height k) s M B L))
    (g : Proof Γ (edge (Path.height k) s M U R))
    (p : Proof Γ (.lt P (two s))) (fx : Proof Γ (Coordinates.fixedBefore s M P L))
    (l : Proof Γ (Coordinates.transport (Path.height k) s M P L R))
    (r : Proof Γ (Coordinates.transport (Path.height k) s M P U V)) :
    Proof Γ (goal k) := by
  let d := PathPack.segment (Laver.Arith.next k.lift) (height k.lift) s.lift M.lift
    B.lift P.lift T.lift (var 0) W.lift
  have a := Proof.here d (raiseCtx Γ)
  have walk := shiftProof w
  simp only [Form.lift, Path.walkSub, shiftEq] at walk
  have left' := shiftProof left
  have right' := shiftProof right
  have fx' := shiftProof fx
  simp only [Form.lift, stripSub, shiftEq] at left' right'
  simp only [Form.lift, fixedBeforeSub, shiftEq] at fx'
  have trk : Proof (d :: raiseCtx Γ) (track k.lift s.lift M.lift B.lift (var 0) T.lift P.lift) :=
    .pair ((Path.raiseOK f).more d) (.pair a.snd.snd.fst
      (.pair ((Coordinates.shiftColumn u).more d) (.pair (walk.more d) a.snd.snd.snd)))
  apply Proof.exE (p := d) path
  rw [goalLift]
  apply goalIntro k.lift s.lift M.lift B.lift (var 0) T.lift P.lift L.lift U.lift R.lift V.lift
  exact .pair trk (.pair (left'.more d) (.pair (right'.more d)
    (.pair ((raiseEdge e).more d) (.pair ((raiseEdge g).more d)
      (.pair ((shiftLess p).more d) (.pair (fx'.more d)
        (.pair ((raiseTransport l).more d) ((raiseTransport r).more d))))))))

end LTF.D.Internal.Exact.Sync
