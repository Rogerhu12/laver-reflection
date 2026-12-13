import LTF.D.SyncRun
import LTF.D.TrialGoal

/-! Reserve four columns for the two qualifying bands. The fifth
is the first column of the path. All five are genuine images. -/
namespace LTF.D.Internal.Exact.Sync

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Supply (edge column tableOK radix)
open LTF.D.Internal.Coordinates (transport transportAt shiftColumn readAt withWitness reindex)
open LTF.D.Internal.Block (readSub readLift)
open LTF.D.Internal.Step (C composition)

variable {n m : Nat} {Γ : Context n}
variable {H K s M B a b c i j x y z U V W T L R P k D A X Y Z len : Term n}

open LTF.D.Internal.Path (height walk)

def first (H D : Term n) := add H D
def second (H D : Term n) := add (first H D) D
def third (H D : Term n) := add (second H D) D
def fourth (H D : Term n) := add (third H D) D
def fifth (H D : Term n) := add (fourth H D) D
def cost (k D : Term n) := pos (fifth (height k) D) D (Laver.Arith.next k)

structure Plan (Γ : Context n) (k K s M B a b P D : Term n) : Prop where
  route : Course Γ (height k) K s M B a b P D
  orbit : Proof Γ (walk s B s M (height k))
  room : Proof Γ (.lt (cost k D) K)

theorem Plan.under (d : Plan Γ k K s M B a b P D) (p : Form (n+1)) :
    Plan (p :: raiseCtx Γ) k.lift K.lift s.lift M.lift B.lift a.lift b.lift P.lift D.lift :=
  ⟨d.route.under p, (raiseRun d.orbit).more p, (shiftLess d.room).more p⟩

theorem Plan.lastBound (d : Plan Γ k K s M B a b P D) :
    Proof Γ (.lt (fifth (height k) D) K) := headLess d.room

theorem Plan.deliver (d : Plan Γ k K s M B a b P D)
    (l : Proof Γ (paired (height k) s M B a B L (first (height k) D)))
    (u : Proof Γ (paired (height k) s M B a L U (second (height k) D)))
    (r : Proof Γ (paired (height k) s M B a U R (third (height k) D)))
    (v : Proof Γ (paired (height k) s M B a R V (fourth (height k) D)))
    (t : Proof Γ (paired (height k) s M B a V T (fifth (height k) D))) :
    Proof Γ (goal k) := by
  have g := d.route.drv
  have lc := l.fst.snd.fst
  have uc := u.fst.snd.fst
  have rc := r.fst.snd.fst
  have vc := v.fst.snd.fst
  have tc := t.fst.snd.fst
  have rt := chainEdge g.levels g.table rc vc tc v.snd t.snd
  have ut := chainEdge g.levels g.table uc rc tc r.snd rt
  have bu := chainEdge g.levels g.table d.route.base lc uc l.snd u.snd
  have bt := chainEdge g.levels g.table d.route.base uc tc bu ut
  have left : Proof Γ (Coordinates.strip (height k) s M L U T) :=
    .pair lc (.pair uc (.pair u.snd ut))
  have right : Proof Γ (Coordinates.strip (height k) s M R V T) :=
    .pair rc (.pair vc (.pair v.snd t.snd))
  have fx := g.fixed d.orbit.fst l.fst.snd.snd.fst
  have lr := g.twoStep l.fst.snd.snd.fst u.fst.snd.snd.fst r.fst.snd.snd.fst
  have uv := g.twoStep u.fst.snd.snd.fst r.fst.snd.snd.fst v.fst.snd.snd.fst
  have path := finishRun (d.route.runTo t bt d.room)
  let p := PathPack.ends (Laver.Arith.next k.lift) (height k.lift) s.lift M.lift B.lift
    P.lift T.lift (var 0)
  have x := shiftProof left
  have y := shiftProof right
  have z := shiftProof fx
  simp only [Form.lift, stripSub, shiftEq] at x y
  simp only [Form.lift, fixedBeforeSub, shiftEq] at z
  apply Proof.exE (p := p) path
  rw [goalLift]
  have h := d.under p
  exact goalTrack (W := var 0) k.lift h.route.drv.table h.route.base h.orbit (Proof.here p _)
    (x.more p) (y.more p) ((raiseEdge l.snd).more p) ((raiseEdge r.snd).more p)
    h.route.drv.bound (z.more p) ((raiseTransport lr).more p) ((raiseTransport uv).more p)

theorem Plan.fromV (d : Plan Γ k K s M B a b P D)
    (l : Proof Γ (paired (height k) s M B a B L (first (height k) D)))
    (u : Proof Γ (paired (height k) s M B a L U (second (height k) D)))
    (r : Proof Γ (paired (height k) s M B a U R (third (height k) D)))
    (v : Proof Γ (paired (height k) s M B a R V (fourth (height k) D))) :
    Proof Γ (goal k) := by
  let p := paired (height k.lift) s.lift M.lift B.lift a.lift V.lift (var 0)
    (fifth (height k.lift) D.lift)
  apply Proof.exE (p := p) (d.route.go v d.lastBound)
  rw [goalLift]
  exact (d.under p).deliver (T := var 0)
    ((raisePaired l).more p) ((raisePaired u).more p) ((raisePaired r).more p) ((raisePaired v).more p)
    (Proof.here p _)

theorem Plan.fromR (d : Plan Γ k K s M B a b P D)
    (l : Proof Γ (paired (height k) s M B a B L (first (height k) D)))
    (u : Proof Γ (paired (height k) s M B a L U (second (height k) D)))
    (r : Proof Γ (paired (height k) s M B a U R (third (height k) D))) :
    Proof Γ (goal k) := by
  let p := paired (height k.lift) s.lift M.lift B.lift a.lift R.lift (var 0)
    (fourth (height k.lift) D.lift)
  apply Proof.exE (p := p) (d.route.go r (headLess d.lastBound))
  rw [goalLift]
  exact (d.under p).fromV (V := var 0)
    ((raisePaired l).more p) ((raisePaired u).more p) ((raisePaired r).more p)
    (Proof.here p _)

theorem Plan.fromU (d : Plan Γ k K s M B a b P D)
    (l : Proof Γ (paired (height k) s M B a B L (first (height k) D)))
    (u : Proof Γ (paired (height k) s M B a L U (second (height k) D))) :
    Proof Γ (goal k) := by
  let p := paired (height k.lift) s.lift M.lift B.lift a.lift U.lift (var 0)
    (third (height k.lift) D.lift)
  apply Proof.exE (p := p) (d.route.go u (headLess (headLess d.lastBound)))
  rw [goalLift]
  exact (d.under p).fromR (R := var 0)
    ((raisePaired l).more p) ((raisePaired u).more p)
    (Proof.here p _)

theorem Plan.fromL (d : Plan Γ k K s M B a b P D)
    (l : Proof Γ (paired (height k) s M B a B L (first (height k) D))) :
    Proof Γ (goal k) := by
  let p := paired (height k.lift) s.lift M.lift B.lift a.lift L.lift (var 0)
    (second (height k.lift) D.lift)
  apply Proof.exE (p := p) (d.route.go l (headLess (headLess (headLess d.lastBound))))
  rw [goalLift]
  exact (d.under p).fromU (U := var 0)
    ((raisePaired l).more p)
    (Proof.here p _)

end LTF.D.Internal.Exact.Sync
