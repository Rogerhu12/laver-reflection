import LTF.D.Intertwine

/-! Transport of a single coordinate and of common coordinate ranges.
The two source digits are determined by the reads in the vertical hits.
Functional reading then identifies the action in the horizontal hit. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C raiseEntry)
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Coordinates (actionSub atMark hitSub)

variable {n m : Nat} {Γ : Context n} {s M a b r U V U' V' i x y t : Term n}

private def finishHit (s M b U V i x : Term n) : Form n :=
  .ex (.and (readF s.lift U.lift i.lift x.lift)
    (.and (readF s.lift V.lift i.lift (var 0))
      (actionF s.lift M.lift b.lift x.lift (var 0))))

private theorem finishHitSub (s M b U V i x : Term n) (σ : Laver.Arith.Sub n m) :
    (finishHit s M b U V i x).sub σ =
      finishHit (s.sub σ) (M.sub σ) (b.sub σ) (U.sub σ) (V.sub σ) (i.sub σ) (x.sub σ) := by
  simp only [finishHit, Form.ex, Form.and, Form.sub, readSub, actionSub, Term.sub, upTerm] <;> rfl

theorem putHit (l : Proof Γ (readF s U i x)) (m : Proof Γ (readF s V i y))
    (e : Proof Γ (actionF s M b x y)) : Proof Γ (hitF s M b U V i) := by
  change Proof Γ (.ex (finishHit s.lift M.lift b.lift U.lift V.lift i.lift (var 0)))
  apply Proof.exI x
  simp only [Form.inst, finishHitSub, Term.sub, unplug]
  apply Proof.exI y
  simp only [Form.inst, Form.and, Form.sub, readSub, actionSub, Term.sub, unplug]
  exact .pair l (.pair m e)

theorem hitLift (s M b U V i : Term n) :
    (hitF s M b U V i).lift = hitF s.lift M.lift b.lift U.lift V.lift i.lift := by
  simp only [Form.lift, hitSub, shiftEq]

theorem raiseHit (h : Proof Γ (hitF s M b U V i)) :
    Proof (raiseCtx Γ) (hitF s.lift M.lift b.lift U.lift V.lift i.lift) := by
  have k := shiftProof h
  rw [hitLift] at k
  exact k

private structure HitProduct (Γ : Context n) (s M a b r : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  ha : Proof Γ (.lt a (two s))
  hb : Proof Γ (.lt b (two s))
  cell : Proof Γ (C (two s) M a b r)

private theorem HitProduct.under (d : HitProduct Γ s M a b r) (p : Form (n+1)) :
    HitProduct (p :: raiseCtx Γ) s.lift M.lift a.lift b.lift r.lift :=
  ⟨(raiseLevels d.levels).more p, (Path.raiseOK d.table).more p,
    (shiftLess d.ha).more p, (shiftLess d.hb).more p, (raiseEntry d.cell).more p⟩

private theorem transferRight (d : HitProduct Γ s M a b r)
    (h : Proof Γ (hitF s M b U V i)) (k : Proof Γ (hitF s M a V V' i))
    (l : Proof Γ (readF s U i x)) (m : Proof Γ (readF s U' i y))
    (u : Proof Γ (actionF s M a x y)) : Proof Γ (hitF s M r U' V' i) := by
  let q := Form.and (readF s.lift.lift V.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift V'.lift.lift i.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0)))
  let p := Form.ex q
  apply Proof.exE (p := p) k
  rw [hitLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [hitLift]
  have e := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have v := atMark ((raiseHit ((raiseHit h).more p)).more q)
    ((shiftRead ((shiftRead l).more p)).more q) e.fst
  have g := (d.under p).under q
  have w := intertwine g.levels g.table g.ha g.hb g.cell
    ((raiseAction ((raiseAction u).more p)).more q) v e.snd.snd
  exact putHit ((shiftRead ((shiftRead m).more p)).more q) e.snd.fst w

theorem transferHit (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r))
    (h : Proof Γ (hitF s M b U V i)) (j : Proof Γ (hitF s M a U U' i))
    (k : Proof Γ (hitF s M a V V' i)) : Proof Γ (hitF s M r U' V' i) := by
  let q := Form.and (readF s.lift.lift U.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift U'.lift.lift i.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0)))
  let p := Form.ex q
  have d : HitProduct Γ s M a b r := ⟨levels, f, ha, hb, c⟩
  apply Proof.exE (p := p) j
  rw [hitLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [hitLift]
  have e := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact transferRight ((d.under p).under q) ((raiseHit ((raiseHit h).more p)).more q)
    ((raiseHit ((raiseHit k).more p)).more q) e.fst e.snd.fst e.snd.snd

theorem transferHits (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r))
    (h : Proof Γ (below t (hitF s.lift M.lift b.lift U.lift V.lift (var 0))))
    (j : Proof Γ (below t (hitF s.lift M.lift a.lift U.lift U'.lift (var 0))))
    (k : Proof Γ (below t (hitF s.lift M.lift a.lift V.lift V'.lift (var 0)))) :
    Proof Γ (below t (hitF s.lift M.lift r.lift U'.lift V'.lift (var 0))) := by
  let p := Form.lt (var 0) t.lift
  have u := Proof.here p (raiseCtx Γ)
  exact .gen (.intro (transferHit ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((shiftLess hb).more p) ((raiseEntry c).more p)
    ((h.fresh.more p).mp u) ((j.fresh.more p).mp u) ((k.fresh.more p).mp u)))

end LTF.D.Internal.Exact
