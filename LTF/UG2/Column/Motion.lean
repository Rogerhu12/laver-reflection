/- Adapted for the G14 column construction from LTF/UG3/Motion.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.FixAll
import LTF.UG2.Column.Opening

/-! A nonidentity source gives a moved index once the rank bound at
    fixed indices is transported. Only clean traces are compared. -/
namespace LTF.UG2.Column.Fix
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Descent (edge I)
open Height (F D memberOfValue clean describes cell inSquare tests)
open Interpolation (opened)
set_option maxRecDepth 8192

private def uniqueAt := all 15 (imp (mem 15 D) (all 18 (imp (edge 92 15 18) (eq 18 15))))
private def idAt : Rule identity uniqueAt := by
  let Γ := [edge 92 60 63,mem 60 D,identity]
  have m : Seq Γ identity := Seq.top.weak.weak
  have t : Seq Γ (Coordinate.total 92 D) := Alpha.convert m.first.second (by decide)
  have c : Seq Γ (imp (Coordinate.total 92 D) (Coordinate.single 92 D)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 92 (by decide)).inst D (by decide)
  have a : Seq Γ (imp (mem 60 D) (Coordinate.singleAt 92 60)) :=
    (c.mp t).inst 60 (by decide)
  have f : Seq Γ (imp (EntryCanon.query 92 60 63)
      (imp (EntryCanon.query 92 60 60) (eq 63 60))) :=
    ((a.mp Seq.top.weak).inst 63 (by decide)).inst 60 (by decide)
  have b : Seq Γ (imp (mem 60 D) (edge 92 60 60)) := m.second.inst 60 (by decide)
  have r : Seq Γ (all 22 (iff (EntryCanon.query 92 60 22) (edge 92 60 22))) :=
    ((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 92 (by decide)).inst 60 (by decide)
  have x : Seq Γ (iff (EntryCanon.query 92 60 63) (edge 92 60 63)) := r.inst 63 (by decide)
  have y : Seq Γ (iff (EntryCanon.query 92 60 60) (edge 92 60 60)) := r.inst 60 (by decide)
  have k := (f.mp (x.second.mp Seq.top)).mp (y.second.mp (b.mp Seq.top.weak))
  have u := Seq.gen 60 (Seq.intro (Seq.gen 63 k.intro (fresh (by decide)))) (fresh (by decide))
  have z : Seq [identity] uniqueAt := Alpha.convert u (by decide)
  exact z.intro.proof

private def readId : Rule identity (tests D (iff (memberOfValue 92) (mem 16 15))) := by
  let Γ := [inSquare D,identity]
  have h : Seq Γ identity := Seq.top.weak
  have d : Seq Γ (inSquare D) := Seq.top
  have t := ((Seq.mp.liftTree idAt).mp h).spec.mp d.first
  have a : Seq Γ (imp (mem 15 D) (edge 92 15 15)) := h.second.inst 15 (by decide)
  have l : Seq Γ (imp (memberOfValue 92) (mem 16 15)) := by
    apply Seq.intro
    let v := conj (edge 92 15 18) (mem 16 18)
    have z : Seq (v::memberOfValue 92::Γ) v := Seq.top
    exact Seq.obtainEx Seq.top (eqMove (t.spec.weak.weak.mp z.first) z.second rfl)
      (fresh (by decide)) (by decide)
  have r : Seq Γ (imp (mem 16 15) (memberOfValue 92)) := by
    apply Seq.intro
    have q : Seq (mem 16 15::Γ) (mem 16 15) := Seq.top
    apply Seq.deny (Seq.pair (a.mp d.first).weak q).weak
    exact (Seq.top (p := all 18 (neg (conj (edge 92 15 18) (mem 16 18))))).inst 15 (by decide)
  have z := Seq.gen 16 (Seq.pair l r).intro (fresh (by decide))
  exact (Seq.gen 15 z (fresh (by decide))).intro.proof

private def action := conj (MapCells.members F) (fixed D)

private def readFixed : Rule action (tests D (iff (memberOfValue F) (mem 16 15))) := by
  let Γ := [inSquare D,action]
  have h : Seq Γ action := Seq.top.weak
  have d : Seq Γ (inSquare D) := Seq.top
  have a : Seq Γ (imp (mem 15 D) (point 15)) := h.second.inst 15 (by decide)
  have b : Seq Γ (imp (mem 16 D) (point 16)) := h.second.inst 16 (by decide)
  have c : Seq Γ (imp (conj (mem 16 D) (mem 15 D))
      (imp (conj (edge F 16 16) (edge F 15 18)) (iff (mem 16 15) (mem 16 18)))) :=
    (((h.first.inst 16 (by decide)).inst 15 (by decide)).inst 16 (by decide)).inst 18 (by decide)
  have s := c.mp (Seq.pair d.second d.first)
  have l : Seq Γ (imp (memberOfValue F) (mem 16 15)) := by
    apply Seq.intro
    let v := conj (edge F 15 18) (mem 16 18)
    have z : Seq (v::memberOfValue F::Γ) v := Seq.top
    have m := (s.weak.weak.mp (Seq.pair (b.mp d.second).second.weak.weak z.first)).second
    exact Seq.obtainEx Seq.top (m.mp z.second) (fresh (by decide)) (by decide)
  have r : Seq Γ (imp (mem 16 15) (memberOfValue F)) := by
    apply Seq.intro
    have q : Seq (mem 16 15::Γ) (mem 16 15) := Seq.top
    apply Seq.deny (Seq.pair (a.mp d.first).second.weak q).weak
    exact (Seq.top (p := all 18 (neg (conj (edge F 15 18) (mem 16 18))))).inst 15 (by decide)
  have z := Seq.gen 16 (Seq.pair l r).intro (fresh (by decide))
  exact (Seq.gen 15 z (fresh (by decide))).intro.proof

private def comparison := conj action (conj identity
  (conj (describes D 3 F) (describes D I 92)))

private def cells : Rule comparison (tests D (iff (cell 3) (cell I))) := by
  let Γ := [inSquare D,comparison]
  have h : Seq Γ comparison := Seq.top.weak
  have f := ((Seq.mp.liftTree readFixed).mp h.first).spec.spec.mp Seq.top
  have g := ((Seq.mp.liftTree readId).mp h.second.first).spec.spec.mp Seq.top
  have x := h.second.second.first.spec.spec.mp Seq.top
  have y := h.second.second.second.spec.spec.mp Seq.top
  have a := Seq.intro (y.second.weak.mp (g.second.weak.mp (f.first.weak.mp (x.first.weak.mp Seq.top))))
  have b := Seq.intro (x.second.weak.mp (f.second.weak.mp (g.first.weak.mp (y.first.weak.mp Seq.top))))
  have z := Seq.gen 16 (Seq.pair a b).intro (fresh (by decide))
  exact (Seq.gen 15 z (fresh (by decide))).intro.proof

def nonidentity : Rule opened (neg (fixed D)) := by
  let Γ := [fixed D,opened]
  have h : Seq Γ opened := Seq.top.weak
  have c := (Seq.mp.liftTree getCarrier).mp h.first
  have q : Seq Γ identity := c.first.first.first.second.first
  have g : Seq Γ generators := c.second.second.second.second
  have d := h.second.second.first
  have f := d.second.first.first
  have m := (Seq.mp.liftTree MapCells.membership).mp (Seq.pair c.first.second f.first)
  have t := (Seq.mp.liftTree cells).mp (Seq.pair (Seq.pair m Seq.top)
    (Seq.pair q (Seq.pair f.second g.first.second)))
  have r : Seq Γ (imp (clean 3) (imp (clean I)
      (imp (tests D (iff (cell 3) (cell I))) (eq 3 I)))) :=
    ((Seq.mp.liftTree (.generalize 47 (.generalize 48 PairExt.compare))).inst 3
      (by decide)).inst I (by decide)
  exact (Seq.deny (((r.mp d.first).mp g.first.first).mp t) h.second.first.second.first).intro.proof

def moved := ex 101 (conj (mem 101 27) (neg (edge F 101 101)))
def rankTransport := all RankRule.H (imp Square.readyRank respects)

private def allFixed : Rule (neg moved) fixesIndices := by
  let Γ := [mem 61 27,neg moved]
  have n : Seq Γ (all 101 (neg (conj (mem 101 27) (neg (edge F 101 101))))) :=
    (Seq.top (p := neg moved)).weak.dne
  have z : Seq Γ (neg (conj (mem 61 27) (neg (edge F 61 61)))) := n.inst 61 (by decide)
  have e : Seq Γ (edge F 61 61) := Seq.raa (Seq.pair Seq.top.weak Seq.top) z.weak
  exact (Seq.gen 61 e.intro (fresh (by decide))).intro.proof

private def fixFromRanks : Rule Square.readyRank (imp respects (imp (neg moved)
    (imp (MapCells.members F) (imp Square.onDomain (fixed D))))) := by
  let Γ := [Square.onDomain,MapCells.members F,neg moved,respects,Square.readyRank]
  have r : Seq Γ Square.readyRank := Seq.top.weak.weak.weak.weak
  have a : Seq Γ respects := Seq.top.weak.weak.weak
  have n : Seq Γ (neg moved) := Seq.top.weak.weak
  have t : Seq Γ (transitive 27) := Alpha.convert r.second (by decide)
  have s := ((Seq.mp.liftTree stabilize).mp a).mp ((Seq.mp.liftTree allFixed).mp n)
  have p : Seq Γ input := Seq.pair t (Seq.pair r.first.first (Seq.pair r.first.second.first
    (Seq.pair Seq.top.weak (Seq.pair Seq.top s))))
  exact ((Seq.mp.liftTree derive).mp p).intro.intro.intro.intro.intro.proof

def motion : Rule opened (imp rankTransport moved) := by
  let Γ := [neg moved,rankTransport,opened]
  have o : Seq Γ opened := Seq.top.weak.weak
  have t : Seq Γ rankTransport := Seq.top.weak
  have c := (Seq.mp.liftTree getCarrier).mp o.first
  have m := (Seq.mp.liftTree MapCells.membership).mp
    (Seq.pair c.first.second o.second.second.first.second.first.first.first)
  have r := (Seq.mp.liftTree Square.ranksAt).mp c.first.first.first.first
  have f : Seq Γ Square.onDomain := o.second.second.first.second.second.second.second.second
  have n : Seq Γ (neg moved) := Seq.top
  have v : Seq Γ (fixed D) := by
    apply Seq.obtainEx r _ (fresh (by decide +kernel)) (by decide)
    have a := ((Seq.mp.liftTree fixFromRanks).mp Seq.top).mp (t.spec.weak.mp Seq.top)
    exact ((a.mp n.weak).mp m.weak).mp f.weak
  exact (Seq.raa v ((Seq.mp.liftTree nonidentity).mp o)).intro.intro.proof

end LTF.UG2.Column.Fix
