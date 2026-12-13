import LTF.D.GuardRead
import LTF.D.IntervalAction
import LTF.D.HitTransfer

/-! The two adjacent hits specify the endpoints of the new guard. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C raiseEntry)

variable {n : Nat} {Γ : Context n} {s M a b r V V' i x z u v : Term n}

theorem guardLift (s M b V i : Term n) :
    (guardF s M b V i).lift = guardF s.lift M.lift b.lift V.lift i.lift := by
  simp only [Form.lift, guardSub, shiftEq]

theorem raiseGuard (h : Proof Γ (guardF s M b V i)) :
    Proof (raiseCtx Γ) (guardF s.lift M.lift b.lift V.lift i.lift) := by
  have k := shiftProof h
  rw [guardLift] at k
  exact k

theorem transferCapped (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r)) (h : Proof Γ (capped s M b x z))
    (l : Proof Γ (actionF s M a x u)) (k : Proof Γ (actionF s M a z v)) :
    Proof Γ (capped s M r u v) := by
  let p := Form.and (actionF s.lift M.lift b.lift x.lift (var 0))
    (.neg (.lt z.lift (var 0)))
  apply Proof.exE (p := p) h
  rw [cappedLift]
  have j := Proof.here p (raiseCtx Γ)
  exact guardMap ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((shiftLess hb).more p) ((raiseEntry c).more p)
    j.fst j.snd ((raiseAction l).more p) ((raiseAction k).more p)

private structure GuardData (Γ : Context n) (s M a b r V i : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  ha : Proof Γ (.lt a (two s))
  hb : Proof Γ (.lt b (two s))
  cell : Proof Γ (C (two s) M a b r)
  source : Proof Γ (guardF s M b V i)

private theorem GuardData.under (d : GuardData Γ s M a b r V i) (p : Form (n+1)) :
    GuardData (p :: raiseCtx Γ) s.lift M.lift a.lift b.lift r.lift V.lift i.lift :=
  ⟨(raiseLevels d.levels).more p, (Path.raiseOK d.table).more p,
    (shiftLess d.ha).more p, (shiftLess d.hb).more p, (raiseEntry d.cell).more p,
    (raiseGuard d.source).more p⟩

private theorem transferNextGuard (d : GuardData Γ s M a b r V i)
    (k : Proof Γ (hitF s M a V V' (Laver.Arith.next i)))
    (l : Proof Γ (readF s V i x)) (m : Proof Γ (readF s V' i u))
    (e : Proof Γ (actionF s M a x u)) : Proof Γ (guardF s M r V' i) := by
  let j := Laver.Arith.next i.lift.lift
  let q := Form.and (readF s.lift.lift V.lift.lift j (var 1))
    (.and (readF s.lift.lift V'.lift.lift j (var 0))
      (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0)))
  let p := Form.ex q
  apply Proof.exE (p := p) k
  rw [guardLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [guardLift]
  have y := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have g := (d.under p).under q
  have h := readGuard g.source ((shiftRead ((shiftRead l).more p)).more q) y.fst
  have t := transferCapped g.levels g.table g.ha g.hb g.cell h
    ((raiseAction ((raiseAction e).more p)).more q) y.snd.snd
  exact putGuard ((shiftRead ((shiftRead m).more p)).more q) y.snd.fst t

theorem transferGuard (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r)) (h : Proof Γ (guardF s M b V i))
    (j : Proof Γ (hitF s M a V V' i)) (k : Proof Γ (hitF s M a V V' (Laver.Arith.next i))) :
    Proof Γ (guardF s M r V' i) := by
  let q := Form.and (readF s.lift.lift V.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift V'.lift.lift i.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0)))
  let p := Form.ex q
  have d : GuardData Γ s M a b r V i := ⟨levels, f, ha, hb, c, h⟩
  apply Proof.exE (p := p) j
  rw [guardLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [guardLift]
  have y := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact transferNextGuard ((d.under p).under q) ((raiseHit ((raiseHit k).more p)).more q)
    y.fst y.snd.fst y.snd.snd

end LTF.D.Internal.Exact
