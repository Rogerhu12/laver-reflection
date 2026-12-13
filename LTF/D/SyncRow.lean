import LTF.D.OrbitPowers
import LTF.D.ImageColumn

/-! Write J for the jump row. On every column after the base,
J * J acts as J, by left distributivity. Squaring this product
under composition gives the same two-step row at every stage. -/
namespace LTF.D.Internal.Exact.Sync

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Coordinates (transport transportAt)
open LTF.D.Internal.Block (readSub readLift)
open LTF.D.Internal.Step (C composition)

variable {n : Nat} {Γ : Context n}
variable {H s M B a b i x y U V W T L P : Term n}

theorem hitRead (h : Proof Γ (hitF s M a U V i))
    (l : Proof Γ (readF s U i x)) (r : Proof Γ (actionF s M a x y)) :
    Proof Γ (readF s V i y) := by
  let q := Form.and (readF s.lift.lift U.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift V.lift.lift i.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0)))
  let p := Form.ex q
  apply Proof.exE (p := p) h
  rw [readLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [readLift]
  have t := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have e := functionalRead _ _ _ _ _ t.fst ((shiftRead ((shiftRead l).more p)).more q)
  have v := single (Coordinates.actCongr t.snd.snd e (.refl _))
    ((raiseAction ((raiseAction r).more p)).more q)
  have d := Proof.replace (readF s.lift.lift.lift V.lift.lift.lift i.lift.lift.lift (var 0)) v
  simp only [Form.inst, readSub, Term.sub, unplug] at d
  exact d t.snd.fst

structure DoubleRow (Γ : Context n) (s M b P : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  small : Proof Γ (.lt b (two s))
  comp : Proof Γ (composition (two s) M b b P)

theorem DoubleRow.under (d : DoubleRow Γ s M b P) (p : Form (n+1)) :
    DoubleRow (p :: raiseCtx Γ) s.lift M.lift b.lift P.lift :=
  ⟨(raiseLevels d.levels).more p, (Path.raiseOK d.table).more p,
   (shiftLess d.small).more p, (raiseComposition d.comp).more p⟩

theorem doubleFinish (d : DoubleRow Γ s M b P)
    (l : Proof Γ (readF s U i x)) (r : Proof Γ (readF s V i y))
    (h : Proof Γ (actionF s M b x y)) (k : Proof Γ (hitF s M b V W i)) :
    Proof Γ (hitF s M P U W i) := by
  let q := Form.and (readF s.lift.lift V.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift W.lift.lift i.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift b.lift.lift (var 1) (var 0)))
  let p := Form.ex q
  apply Proof.exE (p := p) k
  rw [hitLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [hitLift]
  have t := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have e := functionalRead _ _ _ _ _ t.fst ((shiftRead ((shiftRead r).more p)).more q)
  have g := (d.under p).under q
  exact putHit ((shiftRead ((shiftRead l).more p)).more q) t.snd.fst
    (composeAction g.levels g.table g.small g.small g.comp
      ((raiseAction ((raiseAction h).more p)).more q)
      (Coordinates.actCongr t.snd.snd e (.refl _)))

theorem doubleHit (d : DoubleRow Γ s M b P)
    (l : Proof Γ (hitF s M b U V i)) (r : Proof Γ (hitF s M b V W i)) :
    Proof Γ (hitF s M P U W i) := by
  let q := Form.and (readF s.lift.lift U.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift V.lift.lift i.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift b.lift.lift (var 1) (var 0)))
  let p := Form.ex q
  apply Proof.exE (p := p) l
  rw [hitLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [hitLift]
  have t := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact doubleFinish ((d.under p).under q) t.fst t.snd.fst t.snd.snd
    ((raiseHit ((raiseHit r).more p)).more q)

structure Driver (Γ : Context n) (s M a b P : Term n) : Prop extends DoubleRow Γ s M b P where
  jump : Proof Γ (.lt a (two s))
  cell : Proof Γ (C (two s) M a a b)
  bound : Proof Γ (.lt P (two s))

theorem Driver.under (d : Driver Γ s M a b P) (p : Form (n+1)) :
    Driver (p :: raiseCtx Γ) s.lift M.lift a.lift b.lift P.lift :=
  ⟨d.toDoubleRow.under p, (shiftLess d.jump).more p, (Step.raiseEntry d.cell).more p,
    (shiftLess d.bound).more p⟩

theorem Driver.fixed (d : Driver Γ s M a b P) (l : Proof Γ (readF s B (num 0) (num 0)))
    (h : Proof Γ (transport H s M a B L)) : Proof Γ (Coordinates.fixedBefore s M P L) := by
  let p := readF s.lift L.lift (num 0) (var 0)
  have e := d.under p
  have g := transportAt ((raiseTransport h).more p) (zeroBound H.lift)
    ((shiftRead l).more p) (Proof.here p _)
  have v := fixLift e.levels e.table e.jump e.jump e.small e.cell g (Path.noHops _)
  exact .gen (.intro (composeFixes e.levels e.table e.small e.small e.comp v v))

theorem Driver.twoStep (d : Driver Γ s M a b P)
    (u : Proof Γ (transport H s M a T U)) (v : Proof Γ (transport H s M a U V))
    (w : Proof Γ (transport H s M a V W)) : Proof Γ (transport H s M P U W) := by
  have l : Proof Γ (transport H s M b U V) :=
    transferHits (t := Laver.Arith.next H) (U := T) (V := U) (U' := U) (V' := V)
      d.levels d.table d.jump d.jump d.cell u u v
  have r : Proof Γ (transport H s M b V W) :=
    transferHits (t := Laver.Arith.next H) (U := U) (V := V) (U' := V) (V' := W)
      d.levels d.table d.jump d.jump d.cell v v w
  let p := Form.lt (var 0) (Laver.Arith.next H.lift)
  have z := Proof.here p (raiseCtx Γ)
  exact .gen (.intro (doubleHit (d.toDoubleRow.under p)
    ((l.fresh.more p).mp z) ((r.fresh.more p).mp z)))

end LTF.D.Internal.Exact.Sync
