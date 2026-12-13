import LTF.D.ActionValue
import LTF.D.RowComposition

/-! Composition of the partial action graphs of table rows.
Both action premises contain an exact output below the table level.
The intermediate table entry is chosen inside PA. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (composition compositionRead compositionLift composeRows
  datum findEntry raiseEntry)
open LTF.D.Internal.Projection (powerLt)

variable {n : Nat} {Γ : Context n} {s M a b c x y z u t : Term n}

theorem raiseComposition (h : Proof Γ (composition (two s) M a b c)) :
    Proof (raiseCtx Γ) (composition (two s.lift) M.lift a.lift b.lift c.lift) := by
  have k := shiftProof h
  rw [compositionLift] at k
  exact k

theorem composeAtEntry (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (composition (two s) M a b c))
    (r : Proof Γ (actionF s M b x y)) (k : Proof Γ (actionF s M a y z))
    (d : Proof Γ (datum (two s) M b (two x) u)) : Proof Γ (actionF s M c x z) := by
  have uy := readValue r d.snd.fst
  have outer := findEntry f.snd.snd.snd f.snd.fst ha d.fst
  let p := datum (two s.lift) M.lift a.lift u.lift (var 0)
  have v := (Proof.here p (raiseCtx Γ)).snd.fst
  have cv := compositionRead ((raiseComposition h).more p) (powerLt ((shiftLess r.fst).more p))
    ((raiseEntry d.snd.fst).more p) v
  have vz := actionEntry ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((shiftLess d.fst).more p) ((raiseValue uy).more p) v
    ((raiseAction k).more p)
  exact .pair r.fst (Coordinates.withWitness (p := p) outer (.pair cv vz))

theorem composeAction (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (h : Proof Γ (composition (two s) M a b c))
    (r : Proof Γ (actionF s M b x y)) (k : Proof Γ (actionF s M a y z)) :
    Proof Γ (actionF s M c x z) := by
  let p := datum (two s.lift) M.lift b.lift (two x.lift) (var 0)
  apply Proof.exE (p := p) (findEntry f.snd.snd.snd f.snd.fst hb (powerLt r.fst))
  rw [Coordinates.actionLift]
  exact composeAtEntry ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((raiseComposition h).more p) ((raiseAction r).more p)
    ((raiseAction k).more p) (Proof.here p _)

theorem composeFixes (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (h : Proof Γ (composition (two s) M a b c))
    (ra : Proof Γ (fixesF s M a t)) (rb : Proof Γ (fixesF s M b t)) :
    Proof Γ (fixesF s M c t) := by
  let p := Form.lt (var 0) t.lift
  have j := Proof.here p (raiseCtx Γ)
  have r : Proof (p :: raiseCtx Γ) (actionF s.lift M.lift b.lift (var 0) (var 0)) :=
    (rb.fresh.more p).mp j
  have k : Proof (p :: raiseCtx Γ) (actionF s.lift M.lift a.lift (var 0) (var 0)) :=
    (ra.fresh.more p).mp j
  exact .gen (.intro (composeAction ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((shiftLess hb).more p) ((raiseComposition h).more p) r k))

def compositionGraph (s M a b c : Term n) : Form n :=
  let A := actionF s.lift.lift.lift M.lift.lift.lift
  .all (.all (.all (.imp (A b.lift.lift.lift (var 2) (var 1))
    (.imp (A a.lift.lift.lift (var 1) (var 0)) (A c.lift.lift.lift (var 2) (var 0))))))

theorem composeGraph (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (h : Proof Γ (composition (two s) M a b c)) : Proof Γ (compositionGraph s M a b c) := by
  let A := actionF s.lift.lift.lift M.lift.lift.lift
  let r := A b.lift.lift.lift (var 2) (var 1)
  let k := A a.lift.lift.lift (var 1) (var 0)
  have l := raiseLevels (raiseLevels (raiseLevels levels))
  have g := Path.raiseOK (Path.raiseOK (Path.raiseOK f))
  have i := shiftLess (shiftLess (shiftLess ha))
  have j := shiftLess (shiftLess (shiftLess hb))
  have q := raiseComposition (raiseComposition (raiseComposition h))
  exact .gen (.gen (.gen (.intro (.intro (composeAction ((l.more r).more k) ((g.more r).more k)
    ((i.more r).more k) ((j.more r).more k) ((q.more r).more k)
    ((Proof.here r _).more k) (Proof.here k _))))))

def composedRows (s M a b : Term n) : Form n :=
  .ex (.and (.lt (var 0) (two s.lift))
    (.and (composition (two s.lift) M.lift a.lift b.lift (var 0))
      (compositionGraph s.lift M.lift a.lift b.lift (var 0))))

theorem composeActionRows (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s))) :
    Proof Γ (composedRows s M a b) := by
  let p := Form.and (.lt (var 0) (two s.lift))
    (composition (two s.lift) M.lift a.lift b.lift (var 0))
  have k := Proof.here p (raiseCtx Γ)
  have g := composeGraph ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((shiftLess hb).more p) k.snd
  exact Coordinates.withWitness (p := p) (composeRows f.snd.snd.snd f.snd.fst ha hb)
    (.pair k.fst (.pair k.snd g))

theorem raiseFixes (r : Proof Γ (fixesF s M a t)) :
    Proof (raiseCtx Γ) (fixesF s.lift M.lift a.lift t.lift) := by
  have h := shiftProof r
  simp only [fixesF, below, fixBody, Form.lift, Form.sub, Coordinates.actionSub,
    Term.sub, upTerm, shiftEq] at h
  exact h

theorem composeFixedRows (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (ra : Proof Γ (fixesF s M a t)) (rb : Proof Γ (fixesF s M b t)) :
    Proof Γ (.ex (.and (.lt (var 0) (two s.lift))
      (.and (composition (two s.lift) M.lift a.lift b.lift (var 0))
        (fixesF s.lift M.lift (var 0) t.lift)))) := by
  let p := Form.and (.lt (var 0) (two s.lift))
    (composition (two s.lift) M.lift a.lift b.lift (var 0))
  have k := Proof.here p (raiseCtx Γ)
  have j := composeFixes ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((shiftLess hb).more p) k.snd ((raiseFixes ra).more p)
    ((raiseFixes rb).more p)
  exact Coordinates.withWitness (p := p) (composeRows f.snd.snd.snd f.snd.fst ha hb)
    (.pair k.fst (.pair k.snd j))

def composeActionRule (s M a b : Term n) : Form n :=
  .imp (tableOK s M) (.imp (.lt a (two s)) (.imp (.lt b (two s)) (composedRows s M a b)))

theorem composeActionOpen (levels : Proof Γ (allLevels n)) (s M a b : Term n) :
    Proof Γ (composeActionRule s M a b) := by
  let f := tableOK s M
  let l := Form.lt a (two s)
  let r := Form.lt b (two s)
  exact .intro (.intro (.intro (composeActionRows (((levels.more f).more l).more r)
    (((Proof.here f Γ).more l).more r) ((Proof.here l _).more r) (Proof.here r _))))

def composeActionSentence : Form 0 :=
  .imp ltSentence (.all (.all (.all (.all (composeActionRule (var 3) (var 2) (var 1) (var 0))))))

theorem composeActionProof : PA composeActionSentence := by
  apply Proof.intro
  have u := (levelsProof.more ltSentence).mp (.here _ _)
  have r := raiseLevels (raiseLevels (raiseLevels (raiseLevels u)))
  exact .gen (.gen (.gen (.gen (composeActionOpen r (var 3) (var 2) (var 1) (var 0)))))

end LTF.D.Internal.Exact
