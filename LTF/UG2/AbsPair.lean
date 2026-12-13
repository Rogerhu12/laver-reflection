import LTF.UG2.AbsScope
import LTF.UG2.RelativePairs

/-! G14. Absolute tests for ordered pairs and graph entries.
An entry of a graph in the structure bounds both of its coordinates. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Ordered (op)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel ident together negative arrow equiv bounded boundedEx)
open Small (witnessRel obtainRel)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
open Restriction (unordered)

private def unBounds : Rule region
    (imp (here 253) (imp (unordered 253 254 255 19) (bothHere 254 255))) := by
  let Γ := [unordered 253 254 255 19,here 253,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have m : Seq Γ (here 253) := Seq.top.weak
  have e : Seq Γ (unordered 253 254 255 19) := Seq.top
  have x := (e.inst 254 (by decide)).second.mp
    (Seq.intro (Seq.boom (Seq.ax (.refl 254)) Seq.top))
  have y := (e.inst 255 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 255)))
  have a := ((((Seq.mp.liftTree ((down.inst 253 (by decide)).inst 254 (by decide)).proof).mp h).mp m).mp x)
  have b := ((((Seq.mp.liftTree ((down.inst 253 (by decide)).inst 255 (by decide)).proof).mp h).mp m).mp y)
  exact (Seq.pair a b).intro.intro.intro.proof

private def unTest := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 (.generalize 255 unBounds))))

private def unRead : Rule region (imp (here 253) (imp (bothHere 254 255)
    (reads (unordered 253 254 255 19)))) := by
  let Γ := [bothHere 254 255,here 253,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have m : Seq Γ (here 253) := Seq.top.weak
  have q := (Seq.mp.liftTree (Δ := []) (.generalize 101 (.generalize 9 (.generalize 15 (.generalize 16 RelativePairs.double)))))
  have r := ((((q.inst 250 (by decide)).inst 253 (by decide)).inst 254 (by decide)).inst 255 (by decide))
  have a := (Seq.mp.liftTree r.proof).mp (Seq.pair h.first.first (Seq.pair m Seq.top))
  have t : Seq Γ (reads (unordered 253 254 255 19)) := Alpha.convert a (by decide)
  exact t.intro.intro.intro.proof

private def doubleTest := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 (.generalize 255 unRead))))

private def data := conj (unordered 17 254 254 19)
  (conj (unordered 18 254 255 19) (unordered 253 17 18 19))
private def parts : Rule region (imp (here 253) (imp data (bothHere 17 18))) := by
  let Γ := [data,here 253,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have m : Seq Γ (here 253) := Seq.top.weak
  have a := ((((Seq.mp.liftTree (((unTest.inst 253 (by decide)).inst 17 (by decide)).inst 18 (by decide)).proof).mp h).mp m).mp Seq.top.second.second)
  exact a.intro.intro.intro.proof

private def children : Rule region (imp (here 253) (imp (op 253 254 255) (bothHere 254 255))) := by
  let Γ := [data,here 253,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have k := ((Seq.mp.liftTree parts).mp h).mp Seq.top.weak
  have a := ((((Seq.mp.liftTree (((unTest.inst 18 (by decide)).inst 254 (by decide)).inst 255 (by decide)).proof).mp h).mp (k.mp Seq.top).second).mp Seq.top.second.first)
  exact (Height.unpack [17,18] a (by decide)).intro.intro.intro.proof

def pairIn := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 (.generalize 255 children))))

private def comparable : Rule region (imp (here 253) (imp (bothHere 254 255)
    (reads (op 253 254 255)))) := by
  let Γ := [bothHere 254 255,here 253,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have m : Seq Γ (here 253) := Seq.top.weak
  have q : Seq Γ (bothHere 254 255) := Seq.top
  have r : Seq (data::Γ) (bothHere 17 18) :=
    (((Seq.mp.liftTree parts).mp h.weak).mp m.weak).mp Seq.top
  have d : Seq (bothHere 17 18::Γ) (bothHere 17 18) := Seq.top
  have a := ((((Seq.mp.liftTree (((doubleTest.inst 17 (by decide)).inst 254 (by decide)).inst 254 (by decide)).proof).mp h.weak).mp d.first).mp (Seq.pair q.first.weak q.first.weak))
  have b := ((((Seq.mp.liftTree (((doubleTest.inst 18 (by decide)).inst 254 (by decide)).inst 255 (by decide)).proof).mp h.weak).mp d.second).mp q.weak)
  have c := ((((Seq.mp.liftTree (((doubleTest.inst 253 (by decide)).inst 17 (by decide)).inst 18 (by decide)).proof).mp h.weak).mp m.weak).mp d)
  have v : Seq (bothHere 17 18::Γ) (reads data) := together a (together b c)
  exact (twoEx 17 18 (fresh (by decide)) (fresh (by decide)) (by decide) r v).intro.intro.intro.proof

def pairRead := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 (.generalize 255 comparable))))

private def coordinates : Rule region
    (imp (here 253) (imp (query 253 254 255) (bothHere 254 255))) := by
  let Γ := [conj (mem 16 253) (op 16 254 255),here 253,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have u := ((((Seq.mp.liftTree ((down.inst 253 (by decide)).inst 16 (by decide)).proof).mp h).mp Seq.top.weak).mp Seq.top.first)
  have d := ((((Seq.mp.liftTree (((pairIn.inst 16 (by decide)).inst 254 (by decide)).inst 255 (by decide)).proof).mp h).mp u).mp Seq.top.second)
  exact (Height.unpack [16] d (by decide)).intro.intro.intro.proof

def queryIn := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 (.generalize 255 coordinates))))

private def lookup : Rule region (imp (here 253) (imp (bothHere 254 255)
    (reads (query 253 254 255)))) := by
  let Γ := [bothHere 254 255,here 253,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have m : Seq Γ (here 253) := Seq.top.weak
  have q : Seq Γ (bothHere 254 255) := Seq.top
  have d : Seq (mem 16 253::Γ) (here 16) :=
    ((((Seq.mp.liftTree ((down.inst 253 (by decide)).inst 16 (by decide)).proof).mp h.weak).mp m.weak).mp Seq.top)
  have e := ((((Seq.mp.liftTree (((pairRead.inst 16 (by decide)).inst 254 (by decide)).inst 255 (by decide)).proof).mp h.weak).mp d).mp q.weak)
  exact (boundedEx 16 (fresh (by decide)) d (ident _) e).intro.intro.intro.proof

def queryRead := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 (.generalize 255 lookup))))

end LTF.UG2.Absolute
