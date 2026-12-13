import LTF.D.JumpIndex

/-! At stage i a single row has two certified action ranges.
It carries the prefix through i onto the new column and it
translates the suffix from i by the current stride. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Path (walk)
open LTF.D.Internal.Coordinates (transport readAt shiftColumn withWitness)
open LTF.D.Internal.Step (composition composeRows)

variable {n m : Nat} {Γ : Context n} {K H s M B V i a b x : Term n}

structure JumpData (Γ : Context n) (K H s M B V : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  col : Proof Γ (column K s B)
  run : Proof Γ (walk s B s M K)
  bound : Proof Γ (room K H)
  sample : Proof Γ (sampled H s B V)

theorem JumpData.up (d : JumpData Γ K H s M B V) :
    JumpData (raiseCtx Γ) K.lift H.lift s.lift M.lift B.lift V.lift :=
  ⟨raiseLevels d.levels, Path.raiseOK d.table, shiftColumn d.col, raiseRun d.run,
    raiseRoom d.bound, raiseSample d.sample⟩

theorem JumpData.more (d : JumpData Γ K H s M B V) (p : Form n) :
    JumpData (p :: Γ) K H s M B V :=
  ⟨d.levels.more p, d.table.more p, d.col.more p, d.run.more p, d.bound.more p, d.sample.more p⟩

def jumpRow (K H s M B V i a : Term n) : Form n :=
  .and (.lt a (two s)) (.and (shifts K s M B i (stride H i) a) (transport i s M a B V))

def jumpAt (K H s M B V i : Term n) : Form n :=
  .ex (jumpRow K.lift H.lift s.lift M.lift B.lift V.lift i.lift (var 0))

theorem jumpRowSub (K H s M B V i a : Term n) (σ : Laver.Arith.Sub n m) :
    (jumpRow K H s M B V i a).sub σ = jumpRow (K.sub σ) (H.sub σ) (s.sub σ)
      (M.sub σ) (B.sub σ) (V.sub σ) (i.sub σ) (a.sub σ) := by
  simp only [jumpRow, Form.and, Form.sub, shiftsSub, transportSub,
    stride, two, Laver.Arith.next, Term.sub]

theorem jumpAtSub (K H s M B V i : Term n) (σ : Laver.Arith.Sub n m) :
    (jumpAt K H s M B V i).sub σ = jumpAt (K.sub σ) (H.sub σ) (s.sub σ)
      (M.sub σ) (B.sub σ) (V.sub σ) (i.sub σ) := by
  simp only [jumpAt, Form.ex, Form.sub, jumpRowSub, upTerm, Term.sub] <;> rfl

theorem jumpLift (K H s M B V i : Term n) :
    (jumpAt K H s M B V i).lift =
    jumpAt K.lift H.lift s.lift M.lift B.lift V.lift i.lift := by
  simp only [Form.lift, jumpAtSub, shiftEq]

theorem raiseJumpRow (h : Proof Γ (jumpRow K H s M B V i a)) :
    Proof (raiseCtx Γ) (jumpRow K.lift H.lift s.lift M.lift B.lift V.lift i.lift a.lift) :=
  .pair (shiftLess h.fst) (.pair (raiseShifts h.snd.fst) (raiseTransport h.snd.snd))

theorem JumpData.hit (d : JumpData Γ K H s M B V)
    (l : Proof Γ (.lt i (Laver.Arith.next H))) (r : Proof Γ (readF s B i x))
    (v : Proof Γ (shifts K s M B i (stride H i) a)) : Proof Γ (hitF s M a B V i) := by
  let p := joinedRead H.lift s.lift B.lift V.lift i.lift (var 0)
  apply Proof.exE (p := p) (sampleAt d.sample l)
  rw [hitLift]
  have k := Proof.here p (raiseCtx Γ)
  have h := (shiftLess (ltTrans (roomAt d.bound l) (selfNext K))).more p
  have u := (shiftRead r).more p
  exact putHit u k.snd.snd (shiftAt ((raiseShifts v).more p) (irreflexive i.lift) h u k.snd.fst)

theorem JumpData.start (d : JumpData Γ K H s M B V) :
    Proof Γ (jumpAt K H s M B V (num 0)) := by
  let q := stride H (num 0)
  have h := (allOrbitPowers d.levels d.table d.col d.run).spec q
  simp only [Form.inst, powerRowSub, Term.sub, unplug] at h
  let p := shiftRow K.lift s.lift M.lift B.lift (num 0) q.lift (num 0) (var 0)
  have e := d.up.more p
  have j := Proof.here p (raiseCtx Γ)
  have w := e.hit (a := var 0) (i := num 0) (x := num 0) (zeroBound H.lift) e.run.fst j.snd.snd
  exact withWitness (p := p) h (.pair j.fst (.pair j.snd.snd (extendTransport (Path.noHops _) w)))

theorem JumpData.combine (d : JumpData Γ K H s M B V)
    (h : Proof Γ (.lt i H)) (v : Proof Γ (jumpRow K H s M B V i a))
    (r : Proof Γ (readF s B (Laver.Arith.next i) x))
    (u : Proof Γ (shiftRow K s M B (Laver.Arith.next i) (stride H i) x b)) :
    Proof Γ (jumpAt K H s M B V (Laver.Arith.next i)) := by
  let p := Form.and (.lt (var 0) (two s.lift))
    (composition (two s.lift) M.lift a.lift b.lift (var 0))
  have e := d.up.more p
  have g := (raiseJumpRow v).more p
  have j := (raiseShiftRow u).more p
  have k := Proof.here p (raiseCtx Γ)
  have w := (shiftRead r).more p
  have l := (shiftLess h).more p
  have t : DoubleStep (p :: raiseCtx Γ) K.lift s.lift M.lift B.lift a.lift b.lift
      (var 0) i.lift (stride H.lift i.lift) (stride H.lift (Laver.Arith.next i.lift)) :=
    ⟨⟨e.levels, e.table, e.col, g.fst, j.fst, k.snd⟩, g.snd.fst, j.snd.snd,
      stridePos _ _, strideStep _ _⟩
  have old := t.rows.keepPrefix w j.snd.fst (ltTrans l (roomBase e.bound)) g.snd.snd
  have last := e.hit ((bothSucc i.lift H.lift).closed.mp l) w t.result
  exact withWitness (p := p) (composeRows d.table.snd.snd.snd d.table.snd.fst v.fst u.fst)
    (.pair k.fst (.pair t.result (extendTransport old last)))

end LTF.D.Internal.Exact
