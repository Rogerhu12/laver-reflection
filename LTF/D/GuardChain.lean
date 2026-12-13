import LTF.D.GuardTransfer
import LTF.D.EdgeIntro

/-! The gap used to compose the guards is strictly between
the digit i+1 of V and the digit i of W. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK column edge)
open LTF.D.Internal.Step (C raiseEntry)
open LTF.D.Internal.Coordinates (shiftColumn readPair readings atMark)
variable {n : Nat} {Γ : Context n} {s H M a b r V W i x z u v : Term n}

private structure GuardChain (Γ : Context n) (H s M a b r V W i : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  ha : Proof Γ (.lt a (two s))
  hb : Proof Γ (.lt b (two s))
  cell : Proof Γ (C (two s) M a b r)
  left : Proof Γ (column H s V)
  right : Proof Γ (column H s W)
  gap : Proof Γ (edge H s M V W)
  bound : Proof Γ (.lt i H)
  first : Proof Γ (guardF s M b V i)
  hit : Proof Γ (hitF s M a V W i)
  last : Proof Γ (guardF s M a W i)

private theorem GuardChain.under (d : GuardChain Γ H s M a b r V W i) (p : Form (n+1)) :
    GuardChain (p :: raiseCtx Γ) H.lift s.lift M.lift a.lift b.lift r.lift V.lift W.lift i.lift :=
  ⟨(raiseLevels d.levels).more p, (Path.raiseOK d.table).more p,
    (shiftLess d.ha).more p, (shiftLess d.hb).more p, (raiseEntry d.cell).more p,
    (shiftColumn d.left).more p, (shiftColumn d.right).more p, (raiseEdge d.gap).more p,
    (shiftLess d.bound).more p, (raiseGuard d.first).more p, (raiseHit d.hit).more p,
    (raiseGuard d.last).more p⟩

private theorem chainCaps (d : GuardChain Γ H s M a b r V W i)
    (h : Proof Γ (capped s M b x z)) (l : Proof Γ (actionF s M a x u))
    (g : Proof Γ (.lt z u)) (k : Proof Γ (capped s M a u v)) :
    Proof Γ (capped s M r u v) := by
  let p := Form.and (actionF s.lift M.lift b.lift x.lift (var 0))
    (.neg (.lt z.lift (var 0)))
  let q := Form.and (actionF s.lift.lift M.lift.lift a.lift.lift u.lift.lift (var 0))
    (.neg (.lt v.lift.lift (var 0)))
  apply Proof.exE (p := p) h
  rw [cappedLift]
  have y := Proof.here p (raiseCtx Γ)
  have t := shiftProof k
  rw [cappedLift] at t
  apply Proof.exE (p := q) (t.more p)
  rw [cappedLift]
  have w := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have e := (d.under p).under q
  have f := shiftProof y.snd
  simp only [Form.lift, Form.sub, shiftEq] at f
  exact guardTrans e.levels e.table e.ha e.hb e.cell ((raiseAction y.fst).more q) (f.more q)
    ((raiseAction ((raiseAction l).more p)).more q) ((shiftLess ((shiftLess g).more p)).more q)
    w.fst w.snd

private theorem chainAtDigits (d : GuardChain Γ H s M a b r V W i)
    (rx : Proof Γ (readF s V i x)) (rz : Proof Γ (readF s V (Laver.Arith.next i) z))
    (ru : Proof Γ (readF s W i u)) (rv : Proof Γ (readF s W (Laver.Arith.next i) v)) :
    Proof Γ (guardF s M r W i) := by
  have j := (bothSucc i H).closed.mp d.bound
  have g := beforeEdge d.left d.right d.gap j (ltTrans d.bound (selfNext H)) rz ru
  exact putGuard ru rv (chainCaps d (readGuard d.first rx rz) (atMark d.hit rx ru) g
    (readGuard d.last ru rv))

private theorem chainAtSource (d : GuardChain Γ H s M a b r V W i)
    (rx : Proof Γ (readF s V i x)) (rz : Proof Γ (readF s V (Laver.Arith.next i) z)) :
    Proof Γ (guardF s M r W i) := by
  let q := readings s.lift.lift W.lift.lift i.lift.lift (var 1) (var 0)
  let p := Form.ex q
  apply Proof.exE (p := p) (readPair d.right d.bound)
  rw [guardLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [guardLift]
  have k := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact chainAtDigits ((d.under p).under q) ((shiftRead ((shiftRead rx).more p)).more q)
    ((shiftRead ((shiftRead rz).more p)).more q) k.fst k.snd.fst

theorem chainGuard (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r)) (v : Proof Γ (column H s V))
    (w : Proof Γ (column H s W)) (e : Proof Γ (edge H s M V W)) (hi : Proof Γ (.lt i H))
    (h : Proof Γ (guardF s M b V i)) (j : Proof Γ (hitF s M a V W i))
    (k : Proof Γ (guardF s M a W i)) : Proof Γ (guardF s M r W i) := by
  let q := readings s.lift.lift V.lift.lift i.lift.lift (var 1) (var 0)
  let p := Form.ex q
  have d : GuardChain Γ H s M a b r V W i := ⟨levels, f, ha, hb, c, v, w, e, hi, h, j, k⟩
  apply Proof.exE (p := p) (readPair v hi)
  rw [guardLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [guardLift]
  have t := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact chainAtSource ((d.under p).under q) t.fst t.snd.fst

end LTF.D.Internal.Exact
