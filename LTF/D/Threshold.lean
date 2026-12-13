import LTF.D.OrbitPowers
import LTF.D.Intertwine

/-! A row which starts shifting at a specified orbit index. If b is
the j-th power of row one, use the product b * 1. For i = j + k
intertwining compares the consecutive readings at k and k+1 with
the readings at i and i+1. No action at index K+1 is needed. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Coordinates (shiftColumn readPair readings second reindex actionLift withWitness)
open LTF.D.Internal.Path (walk)
open LTF.D.Internal.Step (C datum findEntry raiseEntry tailLess)

variable {n : Nat} {Γ : Context n} {K s M B j b a i k x y z t : Term n}

private structure ThresholdData (Γ : Context n) (K s M B j b a : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  col : Proof Γ (column K s B)
  path : Proof Γ (walk s B s M K)
  row : Proof Γ (shiftRow K s M B (num 0) j (num 0) b)
  cell : Proof Γ (C (two s) M b (num 1) a)

private theorem ThresholdData.up (d : ThresholdData Γ K s M B j b a) :
    ThresholdData (raiseCtx Γ) K.lift s.lift M.lift B.lift j.lift b.lift a.lift :=
  ⟨raiseLevels d.levels, Path.raiseOK d.table, shiftColumn d.col, raiseRun d.path,
    raiseShiftRow d.row, raiseEntry d.cell⟩

private theorem ThresholdData.more (d : ThresholdData Γ K s M B j b a) (p : Form n) :
    ThresholdData (p :: Γ) K s M B j b a :=
  ⟨d.levels.more p, d.table.more p, d.col.more p, d.path.more p, d.row.more p, d.cell.more p⟩

private theorem ThresholdData.atPair (d : ThresholdData Γ K s M B j b a)
    (h : Proof Γ (runInput K s B j (num 1) i x y))
    (e : Proof Γ (.eq i (add j k))) (l : Proof Γ (.lt k K))
    (r : Proof Γ (readings s B k z t)) : Proof Γ (actionF s M a x y) := by
  have p := tr e (addSwap j k)
  have q := tr (addR (num 1) p) (sym (succAdd k j))
  have m := (cancelSuccLt i K).closed.mp h.snd.fst
  have u := shiftAt d.row.snd.snd (notLtZero k)
    (leftLt (sym p) (ltTrans m (selfNext K))) r.fst (reindex h.snd.snd.fst p)
  have v := orbitAction d.path l r.fst r.snd.fst
  have w := shiftAt d.row.snd.snd (notLtZero (Laver.Arith.next k))
    (leftLt (sym q) h.snd.fst) r.snd.fst (reindex h.snd.snd.snd q)
  exact intertwine d.levels d.table d.row.fst d.table.snd.fst d.cell u v w

private theorem ThresholdData.atGap (d : ThresholdData Γ K s M B j b a)
    (h : Proof Γ (runInput K s B j (num 1) i x y))
    (e : Proof Γ (.eq i (add j k))) : Proof Γ (actionF s M a x y) := by
  have l := tailLess (leftLt (sym e) ((cancelSuccLt i K).closed.mp h.snd.fst))
  let p := second s.lift B.lift k.lift (var 0)
  let q := readings s.lift.lift B.lift.lift k.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) (readPair d.col l)
  rw [actionLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [actionLift]
  have g := shiftProof h
  simp only [Form.lift, runInputSub, Term.sub, shiftEq] at g
  have m := shiftProof (g.more p)
  simp only [Form.lift, runInputSub, Term.sub, shiftEq] at m
  exact ((d.up.more p).up.more q).atPair (z := var 1) (t := var 0)
    (m.more q) ((shiftEqual ((shiftEqual e).more p)).more q)
    ((shiftLess ((shiftLess l).more p)).more q) (Proof.here q _)

private theorem ThresholdData.step (d : ThresholdData Γ K s M B j b a)
    (h : Proof Γ (runInput K s B j (num 1) i x y)) : Proof Γ (actionF s M a x y) := by
  let p := Form.eq i.lift (add j.lift (var 0))
  apply Proof.exE (p := p) ((gapOfNot j i).closed.mp h.fst)
  rw [actionLift]
  have g := shiftProof h
  simp only [Form.lift, runInputSub, Term.sub, shiftEq] at g
  exact (d.up.more p).atGap (k := var 0) (g.more p) (Proof.here p _)

private theorem ThresholdData.result (d : ThresholdData Γ K s M B j b a)
    (hj : Proof Γ (.lt j (Laver.Arith.next K))) (v : Proof Γ (readF s B j x)) :
    Proof Γ (shiftRow K s M B j (num 1) x a) := by
  have r := productBound d.table d.row.fst d.table.snd.fst d.cell
  have t := shiftAt d.row.snd.snd (notLtZero (num 0)) (leftLt (zeroPlus j) hj)
    d.path.fst (reindex v (sym (zeroPlus j)))
  have f := fixLift d.levels d.table d.row.fst d.table.snd.fst r d.cell t (Path.noHops _)
  let p := runInput K.lift.lift.lift s.lift.lift.lift B.lift.lift.lift j.lift.lift.lift
    (num 1) (var 2) (var 1) (var 0)
  exact .pair r (.pair f (.gen (.gen (.gen (.intro ((d.up.up.up.more p).step (.here p _)))))))

private theorem thresholdProduct (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (h : Proof Γ (.lt j (Laver.Arith.next K))) (v : Proof Γ (readF s B j x))
    (r : Proof Γ (shiftRow K s M B (num 0) j (num 0) b)) :
    Proof Γ (powerRow K s M B j (num 1) x) := by
  let p := datum (two s.lift) M.lift b.lift (num 1) (var 0)
  apply withWitness (p := p) (findEntry f.snd.snd.snd f.snd.fst r.fst f.snd.fst)
  have d : ThresholdData (p :: raiseCtx Γ) K.lift s.lift M.lift B.lift j.lift b.lift (var 0) :=
    ⟨(raiseLevels levels).more p, (Path.raiseOK f).more p, (shiftColumn u).more p,
      (raiseRun w).more p, (raiseShiftRow r).more p, (Proof.here p _).snd.fst⟩
  exact d.result ((shiftLess h).more p) ((shiftRead v).more p)

theorem thresholdAt (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (h : Proof Γ (.lt j (Laver.Arith.next K))) (v : Proof Γ (readF s B j x)) :
    Proof Γ (powerRow K s M B j (num 1) x) := by
  let p := shiftRow K.lift s.lift M.lift B.lift (num 0) j.lift (num 0) (var 0)
  have r := (allOrbitPowers levels f u w).spec j
  simp only [Form.inst, powerRowSub, Term.sub, unplug] at r
  apply Proof.exE (p := p) r
  simp only [Form.lift, powerRowSub, Term.sub, shiftEq]
  exact thresholdProduct (b := var 0) ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftColumn u).more p) ((raiseRun w).more p) ((shiftLess h).more p)
    ((shiftRead v).more p) (Proof.here p _)

theorem thresholdPowerAt (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (h : Proof Γ (.lt j (Laver.Arith.next K))) (v : Proof Γ (readF s B j x))
    (q : Term n) : Proof Γ (powerRow K s M B j q x) := by
  let p := shiftRow K.lift s.lift M.lift B.lift j.lift (num 1) x.lift (var 0)
  apply Proof.exE (p := p) (thresholdAt levels f u w h v)
  simp only [Form.lift, powerRowSub, shiftEq]
  rw [digitSplit] at v
  exact powerAt (a := var 0) ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftColumn u).more p) (noReverse ((shiftLess v.fst).more p)) (Proof.here p _) q.lift

def thresholdInput (K s M B j x : Term n) : Form n :=
  .and (tableOK s M) (.and (column K s B) (.and (walk s B s M K)
    (.and (.lt j (Laver.Arith.next K)) (readF s B j x))))

def thresholdRule (K s M B j x q : Term n) : Form n :=
  .imp (thresholdInput K s M B j x) (powerRow K s M B j q x)

theorem thresholdOpen (K s M B j x q : Term n) :
    Proof [allLevels n] (thresholdRule K s M B j x q) := by
  let p := thresholdInput K s M B j x
  have t := Proof.here p [allLevels n]
  exact .intro (thresholdPowerAt ((Proof.here (allLevels n) []).more p) t.fst t.snd.fst
    t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd q)

def thresholdSentence : Form 0 := .imp ltSentence (close
  (thresholdRule (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7))

theorem thresholdProof : PA thresholdSentence :=
  closeLevels (n := 7) (thresholdOpen (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
