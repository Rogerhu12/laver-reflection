import LTF.D.ActionValue
import LTF.D.FixedBelow
import LTF.D.Distrib

/-! Left distributivity induces an intertwining law for realized actions.
Every auxiliary product is taken in the same certified table. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C datum findEntry raiseEntry)
open LTF.D.Internal.Projection (powerLt)

variable {n : Nat} {Γ : Context n} {s M a b r x y z t i j k : Term n}

theorem productBound (f : Proof Γ (tableOK s M)) (ha : Proof Γ (.lt a (two s)))
    (hb : Proof Γ (.lt b (two s))) (c : Proof Γ (C (two s) M a b r)) :
    Proof Γ (.lt r (two s)) := by
  let p := datum (two s.lift) M.lift a.lift b.lift (var 0)
  apply Proof.exE (p := p) (findEntry f.snd.snd.snd f.snd.fst ha hb)
  have h := Proof.here p (raiseCtx Γ)
  have e := Step.LD.single h.snd.fst ((raiseEntry c).more p)
  simp only [Form.lift, Form.sub, shiftEq]
  exact leftLt (sym e) h.fst

theorem productCut (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r)) (v : Proof Γ (valueF s x b))
    (u : Proof Γ (actionF s M a x y)) :
    Proof Γ (.and (fixesF s M r y) (increases s M r y)) :=
  atCritical levels f (productBound f ha hb c) (actionEntry levels f ha hb v c u)

theorem productFixes (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r)) (v : Proof Γ (valueF s x b))
    (u : Proof Γ (actionF s M a x y)) : Proof Γ (fixesF s M r y) :=
  (productCut levels f ha hb c v u).fst

private structure Diagram (Γ : Context n) (s M a b r x y z t : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  ha : Proof Γ (.lt a (two s))
  hb : Proof Γ (.lt b (two s))
  cell : Proof Γ (C (two s) M a b r)
  left : Proof Γ (actionF s M a x y)
  right : Proof Γ (actionF s M b x z)
  outer : Proof Γ (actionF s M a z t)

private theorem Diagram.under (d : Diagram Γ s M a b r x y z t) (p : Form (n+1)) :
    Diagram (p :: raiseCtx Γ) s.lift M.lift a.lift b.lift r.lift x.lift y.lift z.lift t.lift :=
  ⟨(raiseLevels d.levels).more p, (Path.raiseOK d.table).more p,
    (shiftLess d.ha).more p, (shiftLess d.hb).more p, (raiseEntry d.cell).more p,
    (raiseAction d.left).more p, (raiseAction d.right).more p, (raiseAction d.outer).more p⟩

/-- If i = b * 2^x and j = a * 2^x, the entry k = a * i
is also the entry at row r = a * b and column j. -/
private theorem squareCell (d : Diagram Γ s M a b r x y z t)
    (l : Proof Γ (datum (two s) M b (two x) i))
    (m : Proof Γ (datum (two s) M a (two x) j))
    (v : Proof Γ (C (two s) M a i k)) : Proof Γ (C (two s) M r j k) := by
  let p := datum (two s.lift) M.lift r.lift j.lift (var 0)
  have hr := productBound d.table d.ha d.hb d.cell
  apply Proof.exE (p := p) (findEntry d.table.snd.snd.snd d.table.snd.fst hr m.fst)
  rw [Step.entryLift]
  have u := d.under p
  have h := Proof.here p (raiseCtx Γ)
  have e := Step.distribEq u.table.snd.snd.snd u.ha u.hb (powerLt u.left.fst)
    ((raiseEntry l.snd.fst).more p) u.cell ((raiseEntry m.snd.fst).more p)
    ((raiseEntry v).more p) h.snd.fst
  exact Step.moveEntry h.snd.fst (sym e)

private theorem readSquare (d : Diagram Γ s M a b r x y z t)
    (l : Proof Γ (datum (two s) M b (two x) i))
    (m : Proof Γ (datum (two s) M a (two x) j))
    (v : Proof Γ (C (two s) M a i k)) : Proof Γ (actionF s M r y t) := by
  have hx := powerLt d.left.fst
  have val := powerValue d.left.fst
  have vi := actionEntry d.levels d.table d.hb hx val l.snd.fst d.right
  have vj := actionEntry d.levels d.table d.ha hx val m.snd.fst d.left
  have vk := actionEntry d.levels d.table d.ha l.fst vi v d.outer
  have hr := productBound d.table d.ha d.hb d.cell
  exact entryToAction d.levels d.table hr m.fst vj (squareCell d l m v) vk

private theorem fillSquare (d : Diagram Γ s M a b r x y z t)
    (l : Proof Γ (datum (two s) M b (two x) i))
    (m : Proof Γ (datum (two s) M a (two x) j)) : Proof Γ (actionF s M r y t) := by
  let p := datum (two s.lift) M.lift a.lift i.lift (var 0)
  apply Proof.exE (p := p) (findEntry d.table.snd.snd.snd d.table.snd.fst d.ha l.fst)
  rw [Coordinates.actionLift]
  exact readSquare (d.under p) ((Step.datumLift l).more p) ((Step.datumLift m).more p)
    (Proof.here p (raiseCtx Γ)).snd.fst

private theorem fillLeft (d : Diagram Γ s M a b r x y z t)
    (l : Proof Γ (datum (two s) M b (two x) i)) : Proof Γ (actionF s M r y t) := by
  let p := datum (two s.lift) M.lift a.lift (two x.lift) (var 0)
  apply Proof.exE (p := p) (findEntry d.table.snd.snd.snd d.table.snd.fst d.ha
    (powerLt d.left.fst))
  rw [Coordinates.actionLift]
  exact fillSquare (j := var 0) (d.under p) ((Step.datumLift l).more p) (.here p _)

theorem intertwine (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r))
    (u : Proof Γ (actionF s M a x y)) (v : Proof Γ (actionF s M b x z))
    (w : Proof Γ (actionF s M a z t)) : Proof Γ (actionF s M r y t) := by
  let p := datum (two s.lift) M.lift b.lift (two x.lift) (var 0)
  have d : Diagram Γ s M a b r x y z t := ⟨levels, f, ha, hb, c, u, v, w⟩
  apply Proof.exE (p := p) (findEntry f.snd.snd.snd f.snd.fst hb (powerLt u.fst))
  rw [Coordinates.actionLift]
  exact fillLeft (i := var 0) (d.under p) (.here p _)

end LTF.D.Internal.Exact
