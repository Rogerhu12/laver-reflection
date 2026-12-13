import LTF.UG2.AbsGraph
import LTF.C.AtomicClause

/-! G14. Comparing the readings of two satisfaction tables is absolute.
The two assignments are bounded by rectangles. The values witnessing
the transport of a coordinate are already present in the graph. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps agreement comparison agree raw)
open Coordinate (transport moves)
open EntryCanon (query)
open Relation (fresh)
open Relativize (equiv together bounded boundedEx)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def sameRead : Rule region (imp (here 7) (imp (bothHere 8 9)
    (imp (bothHere 10 11) (reads agreement)))) := by
  let Γ := [mem 22 7,bothHere 10 11,bothHere 8 9,here 7,region]
  have h : Seq Γ region := Seq.top.weak.weak.weak.weak
  have t : Seq Γ (bothHere 8 9) := Seq.top.weak.weak
  have s : Seq Γ (bothHere 10 11) := Seq.top.weak
  have d : Seq Γ (here 22) :=
    (((Seq.mp.liftTree ((down.inst 7 (by decide)).inst 22 (by decide)).proof).mp h).mp
      Seq.top.weak.weak.weak).mp Seq.top
  have a : Seq Γ (reads (query 8 22 10)) :=
    (((Seq.mp.liftTree (((queryRead.inst 8 (by decide)).inst 22 (by decide)).inst 10
      (by decide)).proof).mp h).mp t.first).mp (Seq.pair d s.first)
  have b : Seq Γ (reads (query 9 22 11)) :=
    (((Seq.mp.liftTree (((queryRead.inst 9 (by decide)).inst 22 (by decide)).inst 11
      (by decide)).proof).mp h).mp t.second).mp (Seq.pair d s.second)
  exact (bounded 22 (fresh (by decide)) d (Relativize.ident _) (equiv a b)).intro.intro.intro.intro.proof

private def values := conj (query 10 36 45) (conj (query 11 36 46) (query 5 45 46))

private def transportRead : Rule region (imp (bothHere 5 6) (imp (bothHere 10 11)
    (reads moves))) := by
  let Γ := [mem 36 6,bothHere 10 11,bothHere 5 6,region]
  have h : Seq Γ region := Seq.top.weak.weak.weak
  have g : Seq Γ (bothHere 5 6) := Seq.top.weak.weak
  have s : Seq Γ (bothHere 10 11) := Seq.top.weak
  have d : Seq Γ (here 36) :=
    (((Seq.mp.liftTree ((down.inst 6 (by decide)).inst 36 (by decide)).proof).mp h).mp
      g.second).mp Seq.top
  have u : Seq (values::Γ) (bothHere 45 46) :=
    (((Seq.mp.liftTree (((queryIn.inst 5 (by decide)).inst 45 (by decide)).inst 46
      (by decide)).proof).mp h.weak).mp g.first.weak).mp Seq.top.second.second
  let Δ := bothHere 45 46::Γ
  have z : Seq Δ (bothHere 45 46) := Seq.top
  have a : Seq Δ (reads (query 10 36 45)) :=
    (((Seq.mp.liftTree (((queryRead.inst 10 (by decide)).inst 36 (by decide)).inst 45
      (by decide)).proof).mp h.weak).mp s.first.weak).mp (Seq.pair d.weak z.first)
  have b : Seq Δ (reads (query 11 36 46)) :=
    (((Seq.mp.liftTree (((queryRead.inst 11 (by decide)).inst 36 (by decide)).inst 46
      (by decide)).proof).mp h.weak).mp s.second.weak).mp (Seq.pair d.weak z.second)
  have c : Seq Δ (reads (query 5 45 46)) :=
    (((Seq.mp.liftTree (((queryRead.inst 5 (by decide)).inst 45 (by decide)).inst 46
      (by decide)).proof).mp h.weak).mp g.first.weak).mp z
  have v : Seq Γ (reads (transport 36)) :=
    twoEx 45 46 (fresh (by decide)) (fresh (by decide)) (by decide) u
      (together a (together b c))
  exact (bounded 36 (fresh (by decide)) d (Relativize.ident _) v).intro.intro.intro.proof

private def targetRead : Rule region (imp (here 4) (imp (bothHere 5 6) (imp (here 7)
    (imp (bothHere 8 9) (imp (here 10) (reads (ex 11 comparison))))))) := by
  let Γ := [here 10,bothHere 8 9,here 7,bothHere 5 6,here 4,region]
  have h : Seq Γ region := Seq.top.weak.weak.weak.weak.weak
  have g : Seq Γ (bothHere 5 6) := Seq.top.weak.weak.weak
  have s : Seq Γ (here 10) := Seq.top
  have p := Seq.pair g.second (Seq.top.weak.weak.weak.weak : Seq Γ (here 4))
  have d : Seq (maps 11 6 4::Γ) (here 11) :=
    (((Seq.mp.liftTree (((mapSmall.inst 11 (by decide)).inst 6 (by decide)).inst 4
      (by decide)).proof).mp h.weak).mp p.weak).mp Seq.top
  have e : Seq (here 11::Γ) (reads (maps 11 6 4)) :=
    (((Seq.mp.liftTree (((mapRead.inst 11 (by decide)).inst 6 (by decide)).inst 4
      (by decide)).proof).mp h.weak).mp Seq.top).mp p.weak
  have t := Seq.pair s.weak d
  have a := (((Seq.mp.liftTree transportRead).mp h.weak).mp g.weak).mp t
  have b := ((((Seq.mp.liftTree sameRead).mp h).mp Seq.top.weak.weak).mp Seq.top.weak).weak.mp t
  exact (boundedEx 11 (fresh (by decide)) d e (together a b)).intro.intro.intro.intro.intro.intro.proof

private def agreeRead : Rule region (imp (bothHere 3 4) (imp (bothHere 5 6)
    (imp (here 7) (imp (bothHere 8 9) (reads agree))))) := by
  let Γ := [bothHere 8 9,here 7,bothHere 5 6,bothHere 3 4,region]
  have h : Seq Γ region := Seq.top.weak.weak.weak.weak
  have g : Seq Γ (bothHere 5 6) := Seq.top.weak.weak
  have v : Seq Γ (bothHere 3 4) := Seq.top.weak.weak.weak
  have p := Seq.pair g.second v.first
  have d : Seq (maps 10 6 3::Γ) (here 10) :=
    (((Seq.mp.liftTree (((mapSmall.inst 10 (by decide)).inst 6 (by decide)).inst 3
      (by decide)).proof).mp h.weak).mp p.weak).mp Seq.top
  have e : Seq (here 10::Γ) (reads (maps 10 6 3)) :=
    (((Seq.mp.liftTree (((mapRead.inst 10 (by decide)).inst 6 (by decide)).inst 3
      (by decide)).proof).mp h.weak).mp Seq.top).mp p.weak
  have q := (((Seq.mp.liftTree targetRead).mp h).mp v.second).mp g
  have t := ((q.mp Seq.top.weak).mp Seq.top).weak.mp d
  exact (bounded 10 (fresh (by decide)) d e t).intro.intro.intro.intro.intro.proof

def rawRead : Rule region (imp (bothHere 3 4) (imp (bothHere 5 6)
    (imp (here 7) (imp (bothHere 8 9) (reads raw))))) := by
  let Γ := [bothHere 8 9,here 7,bothHere 5 6,bothHere 3 4,region]
  have h : Seq Γ region := Seq.top.weak.weak.weak.weak
  have q := (((Seq.mp.liftTree agreeRead).mp h).mp Seq.top.weak.weak.weak).mp Seq.top.weak.weak
  have t := (q.mp Seq.top.weak).mp Seq.top
  have p : Seq Γ (reads raw) :=
    (Seq.mp.liftTree (Alpha.sound 96 (reads agree) (reads raw) (by decide +kernel))).mp t
  exact p.intro.intro.intro.intro.intro.proof

end LTF.UG2.Absolute
