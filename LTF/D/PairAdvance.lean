import LTF.D.PairStep

namespace LTF.D.Internal.Projection

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Step
variable {n : Nat} {Γ : Context n} {t : Tables n} {a b x v : Address n}
  {B V : Term n}

theorem advanceCells (f : Proof Γ (frame t a)) (r : Proof Γ (link t b))
    (c : Proof Γ (cells t a b x)) (k : Proof Γ (cells t b one v)) :
    Proof Γ (product t a v) := by
  let p := upper t.lift a.lift one (var 0)
  apply Proof.exE (p := p) (firstPair f.fst f.snd.fst)
  rw [productLift]
  let j : Address (n+2) := ⟨var 1,var 0⟩
  let q := cells t.lift.lift a.lift.lift one j
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [productLift]
  exact simultaneous (t := t.lift.lift) (a := a.lift.lift) (b := b.lift.lift)
    (v := v.lift.lift) (x := x.lift.lift) (u := j)
    (.pair ((shiftFrame ((shiftFrame f).more p)).more q)
      (.pair ((shiftLink ((shiftLink r).more p)).more q)
        (.pair ((shiftCells ((shiftCells c).more p)).more q)
          (.pair (.here q _) ((shiftCells ((shiftCells k).more p)).more q)))))

theorem advanceLocated (f : Proof Γ (frame t a)) (r : Proof Γ (located t a b))
    (k : Proof Γ (cells t b one v)) : Proof Γ (column t a v.hi) := by
  apply giveColumn k.fst
  let p := upper t.lift a.lift b.lift (var 0)
  apply Proof.exE (p := p) r.snd
  rw [productLift]
  let j : Address (n+2) := ⟨var 1,var 0⟩
  let q := cells t.lift.lift a.lift.lift b.lift.lift j
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [productLift]
  exact advanceCells (x := j)
    ((shiftFrame ((shiftFrame f).more p)).more q)
    ((shiftLink ((shiftLink r.fst).more p)).more q)
    (.here q _) ((shiftCells ((shiftCells k).more p)).more q)

theorem advanceRight (f : Proof Γ (frame t a)) (r : Proof Γ (located t a b))
    (k : Proof Γ (C t.D t.N b.hi (num 1) V)) (lt : Proof Γ (.lt V t.D)) :
    Proof Γ (column t a V) := by
  let p := datum t.d.lift t.M.lift b.lo.lift (num 1) (var 0)
  apply Proof.exE (p := p) (firstGrowth f.fst.fst f.fst.snd.snd.fst r.fst.fst)
  rw [columnLift]
  have g := (shiftFrame f).more p
  have s := (shiftLink r.fst).more p
  have l := Proof.here p (raiseCtx Γ)
  have h := (raiseEntry k).more p
  have e := projectOne g.fst.fst g.fst.snd.fst g.fst.snd.snd.fst g.fst.snd.snd.snd.snd
    s.fst s.snd.fst l.fst l.snd.fst h s.snd.snd
  have y : Proof (raiseCtx Γ) (product t a b).lift := shiftProof r.snd
  rw [productLift] at y
  exact advanceLocated (v := ⟨var 0,V.lift⟩) (b := b.lift) g (.pair s (y.more p))
    (.pair (.pair l.fst (.pair ((shiftLess lt).more p) e)) (.pair l.snd.fst h))

theorem advance (f : Proof Γ (frame t a)) (r : Proof Γ (column t a B))
    (k : Proof Γ (C t.D t.N B (num 1) V)) (lt : Proof Γ (.lt V t.D)) :
    Proof Γ (column t a V) := by
  let p := located t.lift a.lift ⟨var 0,B.lift⟩
  apply Proof.exE (p := p) r
  rw [columnLift]
  exact advanceRight (b := ⟨var 0,B.lift⟩) ((shiftFrame f).more p)
    (.here p _) ((raiseEntry k).more p) ((shiftLess lt).more p)

theorem ordinary (f : Proof Γ (frame t a)) :
    Proof (raiseCtx Γ) (boundedStep t.D (column t.lift a.lift (var 0))) := by
  let p := column t.lift a.lift (var 0)
  let b := Form.lt (Laver.Arith.next (var 0)) t.D.lift
  have k := (Proof.here b (raiseCtx Γ)).more p
  have g := ((shiftFrame f).more b).more p
  have hb := ltTrans (selfNext (var 0)) k
  have e := (firstAt t.D.lift t.N.lift (var 0) g.fst.snd.fst hb).fst.mp k
  apply Proof.intro
  apply Proof.intro
  have hs : t.lift.sub (succSub n) = t.lift := by simp only [Tables.lift, Tables.sub, skeep]
  have ha : a.lift.sub (succSub n) = a.lift := by simp only [Address.lift, Address.sub, skeep]
  simp only [columnSub, hs, ha, Term.sub]
  exact advance g (.here p _) e k

theorem wrap (f : Proof Γ (frame t a)) :
    Proof (raiseCtx Γ) (boundedWrap t.D (column t.lift a.lift (var 0))) := by
  let p := column t.lift a.lift (var 0)
  let b := Form.eq (Laver.Arith.next (var 0)) t.D.lift
  have k := (Proof.here b (raiseCtx Γ)).more p
  have g := ((shiftFrame f).more b).more p
  have hb := rightLt (selfNext (var 0)) k
  have e := (firstAt t.D.lift t.N.lift (var 0) g.fst.snd.fst hb).snd.mp k
  apply Proof.intro
  apply Proof.intro
  simp only [Form.inst, columnSub, tablePlug, addressPlug, Term.sub, columnLift]
  exact advance g (.here p _) e (zeroInside g.fst.snd.snd.snd.fst)

theorem allColumns (f : Proof Γ (frame t a)) : Proof Γ (stripe t a) := by
  refine cyclicBelow t.D _ f.fst.snd.snd.snd.fst ?_ (ordinary f) (wrap f)
  simp only [Form.inst, columnSub, tablePlug, addressPlug, Term.sub]
  exact startColumn f.fst f.snd.fst

end LTF.D.Internal.Projection
