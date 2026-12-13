import LTF.D.SyncRow
import LTF.D.PathPack

/-! One jump on a whole coded column. Only its last digit needs a
new orbit address. The column at that address stays in the same table. -/
namespace LTF.D.Internal.Exact.Sync

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Supply (edge column tableOK radix)
open LTF.D.Internal.Coordinates (transport transportAt shiftColumn readAt withWitness reindex)
open LTF.D.Internal.Block (readSub readLift)
open LTF.D.Internal.Step (C composition)

variable {n m : Nat} {Γ : Context n}
variable {H K s M B a b c i j x y z U V W T L R P k D A X Y Z len : Term n}

theorem headLess (h : Proof Γ (.lt (add i D) K)) : Proof Γ (.lt i K) :=
  Step.tailLess (leftLt (addSwap D i) h)

def tip (H s B U i : Term n) : Form n :=
  .and (.neg (.lt i H)) (.ex (.and (readF s.lift B.lift i.lift (var 0))
    (readF s.lift U.lift H.lift (var 0))))

def arrival (H s M B a W U i : Term n) : Form n :=
  .and (.lt U (radix s H)) (.and (column H s U)
    (.and (transport H s M a W U) (tip H s B U i)))

def paired (H s M B a W U i : Term n) : Form n :=
  .and (arrival H s M B a W U i) (edge H s M W U)

def arrives (H s M B a U j : Term n) : Form n :=
  .ex (arrival H.lift s.lift M.lift B.lift a.lift U.lift (var 0) j.lift)

theorem tipSub (H s B U i : Term n) (σ : Laver.Arith.Sub n m) :
    (tip H s B U i).sub σ = tip (H.sub σ) (s.sub σ) (B.sub σ) (U.sub σ) (i.sub σ) := by
  simp only [tip, Form.and, Form.ex, Form.sub, readSub, Term.sub, upTerm] <;> rfl

theorem arrivalSub (H s M B a W U i : Term n) (σ : Laver.Arith.Sub n m) :
    (arrival H s M B a W U i).sub σ = arrival (H.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (a.sub σ) (W.sub σ) (U.sub σ) (i.sub σ) := by
  simp only [arrival, Form.and, Form.sub, radix, Laver.Arith.next, Term.sub,
    PathPack.columnSub, transportSub, tipSub]

theorem pairedSub (H s M B a W U i : Term n) (σ : Laver.Arith.Sub n m) :
    (paired H s M B a W U i).sub σ = paired (H.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (a.sub σ) (W.sub σ) (U.sub σ) (i.sub σ) := by
  simp only [paired, Form.and, Form.sub, arrivalSub, Coordinates.edgeSub]

theorem arrivesSub (H s M B a U j : Term n) (σ : Laver.Arith.Sub n m) :
    (arrives H s M B a U j).sub σ = arrives (H.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (a.sub σ) (U.sub σ) (j.sub σ) := by
  simp only [arrives, Form.ex, Form.sub, arrivalSub, Term.sub, upTerm] <;> rfl

theorem raisePaired (h : Proof Γ (paired H s M B a W U i)) :
    Proof (raiseCtx Γ) (paired H.lift s.lift M.lift B.lift a.lift W.lift U.lift i.lift) := by
  have v := shiftProof h
  simp only [Form.lift, pairedSub, shiftEq] at v
  exact v

theorem tipIntro (bnd : Proof Γ (.neg (.lt i H)))
    (l : Proof Γ (readF s B i x)) (r : Proof Γ (readF s U H x)) :
    Proof Γ (tip H s B U i) := by
  refine .pair bnd (.exI x ?_)
  simp only [Form.inst, Form.and, Form.sub, readSub, Term.sub, unplug]
  exact .pair l r

structure Course (Γ : Context n) (H K s M B a b P D : Term n) : Prop where
  drv : Driver Γ s M a b P
  col : Proof Γ (column K s B)
  base : Proof Γ (column H s B)
  high : Proof Γ (shifts K s M B H D a)

theorem Course.up (d : Course Γ H K s M B a b P D) :
    Course (raiseCtx Γ) H.lift K.lift s.lift M.lift B.lift a.lift b.lift P.lift D.lift :=
  ⟨⟨⟨raiseLevels d.drv.levels, Path.raiseOK d.drv.table, shiftLess d.drv.small,
    raiseComposition d.drv.comp⟩, shiftLess d.drv.jump, Step.raiseEntry d.drv.cell,
    shiftLess d.drv.bound⟩, shiftColumn d.col, shiftColumn d.base, raiseShifts d.high⟩

theorem Course.more (d : Course Γ H K s M B a b P D) (p : Form n) :
    Course (p :: Γ) H K s M B a b P D :=
  ⟨⟨⟨d.drv.levels.more p, d.drv.table.more p, d.drv.small.more p,
    d.drv.comp.more p⟩, d.drv.jump.more p, d.drv.cell.more p, d.drv.bound.more p⟩,
    d.col.more p, d.base.more p, d.high.more p⟩

theorem Course.under (d : Course Γ H K s M B a b P D) (p : Form (n+1)) :
    Course (p :: raiseCtx Γ) H.lift K.lift s.lift M.lift B.lift a.lift b.lift P.lift D.lift :=
  d.up.more p

theorem Course.land (d : Course Γ H K s M B a b P D) (u : Proof Γ (column H s U))
    (low : Proof Γ (.neg (.lt i H))) (bound : Proof Γ (.lt (add i D) K))
    (r : Proof Γ (readF s B i x)) (t : Proof Γ (readF s U H x))
    (v : Proof Γ (readF s B (add i D) y)) :
    Proof Γ (arrives H s M B a U (add i D)) := by
  have z := shiftAt d.high low (ltTrans bound (selfNext K)) r v
  have e := imageColumn d.drv.levels d.drv.table d.drv.jump u t z
  let p := Form.and (.lt (var 0) (radix s.lift H.lift))
    (.and (column H.lift s.lift (var 0))
      (transport H.lift s.lift M.lift a.lift U.lift (var 0)))
  have g := Proof.here p (raiseCtx Γ)
  have w := hitRead (hitAt g.snd.snd (selfNext H.lift))
    ((shiftRead t).more p) ((raiseAction z).more p)
  have l : Proof Γ (.neg (.lt (add i D) H)) :=
    .negI (headLess (.here _ _)) (low.more _)
  have j := shiftProof l
  simp only [Form.lift, Form.sub, Term.sub, shiftEq] at j
  exact withWitness (p := p) e (.pair g.fst (.pair g.snd.fst (.pair g.snd.snd
    (tipIntro (j.more p) ((shiftRead v).more p) w))))

theorem Course.advance (d : Course Γ H K s M B a b P D) (u : Proof Γ (column H s U))
    (t : Proof Γ (tip H s B U i)) (bound : Proof Γ (.lt (add i D) K)) :
    Proof Γ (arrives H s M B a U (add i D)) := by
  let p := Form.and (readF s.lift B.lift i.lift (var 0)) (readF s.lift U.lift H.lift (var 0))
  let q := readF s.lift.lift B.lift.lift (add i.lift.lift D.lift.lift) (var 0)
  apply Proof.exE (p := p) t.snd
  simp only [Form.lift, arrivesSub, Term.sub, shiftEq]
  have k := Proof.here p (raiseCtx Γ)
  have h := (shiftLess bound).more p
  have l := shiftProof t.fst
  simp only [Form.lift, Form.sub, shiftEq] at l
  have j := shiftProof (l.more p)
  simp only [Form.lift, Form.sub, shiftEq] at j
  apply Proof.exE (p := q) (readAt (d.under p).col h)
  simp only [Form.lift, arrivesSub, Term.sub, shiftEq]
  exact ((d.under p).under q).land (i := i.lift.lift) (x := var 1) (y := var 0)
    ((shiftColumn ((shiftColumn u).more p)).more q) (j.more q) ((shiftLess h).more q)
    ((shiftRead k.fst).more q) ((shiftRead k.snd).more q) (Proof.here q _)

theorem Course.launch (d : Course Γ H K s M B a b P D)
    (bound : Proof Γ (.lt (add H D) K)) : Proof Γ (arrives H s M B a B (add H D)) := by
  let p := readF s.lift B.lift H.lift (var 0)
  apply Proof.exE (p := p) (readAt d.col (headLess bound))
  simp only [Form.lift, arrivesSub, Term.sub, shiftEq]
  have k := Proof.here p (raiseCtx Γ)
  exact (d.under p).advance (i := H.lift) (d.under p).base (tipIntro (noSelf _) k k)
    ((shiftLess bound).more p)

def further (H s M B a U j : Term n) : Form n :=
  .ex (paired H.lift s.lift M.lift B.lift a.lift U.lift (var 0) j.lift)

theorem Course.go (d : Course Γ H K s M B a b P D)
    (h : Proof Γ (paired H s M B a W U i)) (bound : Proof Γ (.lt (add i D) K)) :
    Proof Γ (further H s M B a U (add i D)) := by
  let p := arrival H.lift s.lift M.lift B.lift a.lift U.lift (var 0) (add i.lift D.lift)
  have r := d.advance h.fst.snd.fst h.fst.snd.snd.snd bound
  have v := (raisePaired h).more p
  have k := Proof.here p (raiseCtx Γ)
  have g := (d.under p).drv
  have e := mapEdge g.levels g.table g.jump v.snd v.fst.snd.snd.fst k.snd.snd.fst
  exact withWitness (p := p) r (.pair k e)

end LTF.D.Internal.Exact.Sync
