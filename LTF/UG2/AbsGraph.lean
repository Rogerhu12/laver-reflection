import LTF.UG2.AbsLocated

/-! G14. Restricting all quantifiers in functionOn and mapsTo
does not change their truth on a graph and parameters in the rank. -/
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
open AtomicClause (maps)

def functionOn (g d : Nat) := conj (all 36 (imp (mem 36 g)
  (ex 37 (ex 38 (conj (mem 37 d) (op 36 37 38)))))) (Coordinate.total g d)

private def shape := conj (mem 37 254) (op 36 37 38)
private def condition := conj region (bothHere 253 254)

private def clean : Rule condition
    (reads (all 36 (imp (mem 36 253) (ex 37 (ex 38 shape))))) := by
  let Γ := [mem 36 253,condition]
  have h : Seq Γ condition := Seq.top.weak
  have w := ((((Seq.mp.liftTree ((down.inst 253 (by decide)).inst 36 (by decide)).proof).mp h.first).mp h.second.first).mp Seq.top)
  have e : Seq (shape::Γ) (bothHere 37 38) :=
    ((((Seq.mp.liftTree (((pairIn.inst 36 (by decide)).inst 37 (by decide)).inst 38 (by decide)).proof).mp h.first.weak).mp w.weak).mp Seq.top.second)
  have p : Seq (bothHere 37 38::Γ) (reads (op 36 37 38)) :=
    ((((Seq.mp.liftTree (((pairRead.inst 36 (by decide)).inst 37 (by decide)).inst 38 (by decide)).proof).mp h.first.weak).mp w.weak).mp Seq.top)
  have d := twoEx 37 38 (fresh (by decide)) (fresh (by decide)) (by decide) e
    (together (ident _) p)
  exact (bounded 36 (fresh (by decide)) w (ident _) d).intro.proof

private def one := all 38 (imp (query 253 36 38) (eq 37 38))
private def uniqueValue : Rule (conj region (bothHere 253 36)) (reads one) := by
  let c := conj region (bothHere 253 36)
  have h : Seq [c] c := Seq.top
  have d : Seq [query 253 36 38,c] (bothHere 36 38) :=
    ((((Seq.mp.liftTree (((queryIn.inst 253 (by decide)).inst 36 (by decide)).inst 38 (by decide)).proof).mp h.first.weak).mp h.second.first.weak).mp Seq.top)
  have e : Seq [here 38,c] (reads (query 253 36 38)) :=
    ((((Seq.mp.liftTree (((queryRead.inst 253 (by decide)).inst 36 (by decide)).inst 38 (by decide)).proof).mp h.first.weak).mp h.second.first.weak).mp (Seq.pair h.second.second.weak Seq.top))
  exact (bounded 38 (fresh (by decide)) d.second e (ident (eq 37 38))).intro.proof

private def totalRead : Rule condition (reads (Coordinate.total 253 254)) := by
  let Γ := [mem 36 254,condition]
  have h : Seq Γ condition := Seq.top.weak
  have i := ((((Seq.mp.liftTree ((down.inst 254 (by decide)).inst 36 (by decide)).proof).mp h.first).mp h.second.second).mp Seq.top)
  have d : Seq (query 253 36 37::Γ) (bothHere 36 37) :=
    ((((Seq.mp.liftTree (((queryIn.inst 253 (by decide)).inst 36 (by decide)).inst 37 (by decide)).proof).mp h.first.weak).mp h.second.first.weak).mp Seq.top)
  have e : Seq (here 37::Γ) (reads (query 253 36 37)) :=
    ((((Seq.mp.liftTree (((queryRead.inst 253 (by decide)).inst 36 (by decide)).inst 37 (by decide)).proof).mp h.first.weak).mp h.second.first.weak).mp (Seq.pair i.weak Seq.top))
  have u := (Seq.mp.liftTree uniqueValue).mp (Seq.pair h.first (Seq.pair h.second.first i))
  have v := boundedEx 37 (fresh (by decide)) d.second e u.weak
  exact (bounded 36 (fresh (by decide)) i (ident _) v).intro.proof

private def functionTest : Rule region (imp (bothHere 253 254)
    (reads (functionOn 253 254))) := by
  have a : Seq [bothHere 253 254,region] condition := Seq.pair Seq.top.weak Seq.top
  exact (together ((Seq.mp.liftTree clean).mp a)
    ((Seq.mp.liftTree totalRead).mp a)).intro.intro.proof

def functionRead := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 functionTest)))

private def mapTest : Rule region (imp (here 253) (imp (bothHere 254 255)
    (reads (maps 253 254 255)))) := by
  let Γ := [bothHere 254 255,here 253,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have m : Seq Γ (here 253) := Seq.top.weak
  have a := ((Seq.mp.liftTree functionTest).mp h).mp (Seq.pair m Seq.top.first)
  have b : Seq (query 253 36 37::Γ) (bothHere 36 37) :=
    ((((Seq.mp.liftTree (((queryIn.inst 253 (by decide)).inst 36 (by decide)).inst 37 (by decide)).proof).mp h.weak).mp m.weak).mp Seq.top)
  have d : Seq (bothHere 36 37::Γ) (reads (query 253 36 37)) :=
    ((((Seq.mp.liftTree (((queryRead.inst 253 (by decide)).inst 36 (by decide)).inst 37 (by decide)).proof).mp h.weak).mp m.weak).mp Seq.top)
  have z := twoAll 36 37 (fresh (by decide)) (fresh (by decide)) (by decide) b d
    (ident (mem 37 255))
  exact (together a z).intro.intro.intro.proof

def mapRead := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 (.generalize 255 mapTest))))

def boundedBy (g a b : Nat) := all 36 (imp (mem 36 g) (ex 37 (ex 38
  (conj (conj (mem 37 a) (mem 38 b)) (op 36 37 38)))))

private def rectangleBound : Rule region (imp (bothHere 254 255)
    (imp (boundedBy 253 254 255) (here 253))) := by
  let c := conj (here 63) (covers 254 255 63)
  let Γ := [boundedBy 253 254 255,bothHere 254 255,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have s : Seq Γ (ex 63 c) :=
    ((h.second.second.inst 254 (by decide)).inst 255 (by decide)).mp Seq.top.weak
  have x : Seq (c::Γ) c := Seq.top
  have b : Seq (c::Γ) (boundedBy 253 254 255) := Seq.top.weak
  have sub : Seq (c::Γ) (all 36 (imp (mem 36 253) (mem 36 63))) := by
    let p := conj (conj (mem 37 254) (mem 38 255)) (op 36 37 38)
    let Δ := p::mem 36 253::c::Γ
    have y : Seq Δ p := Seq.top
    have u := ((x.second.weak.weak.inst 37 (by decide)).inst 38 (by decide)).mp y.first
    have z := (((Seq.mp.liftTree ((((containsPair.inst 63 (by decide)).inst 36 (by decide)).inst 37 (by decide)).inst 38 (by decide)).proof).mp u).mp y.second)
    have a := (Height.unpack [37,38] z (by decide)).intro.mp (b.weak.spec.mp Seq.top)
    exact Seq.gen 36 a.intro (fresh (by decide))
  have t := ((h.first.second.second.weak.inst 63 (by decide)).mp x.first).inst 253 (by decide)
  have v := t.mp (Alpha.convert sub (by decide))
  exact (Seq.obtainEx s v (fresh (by decide)) (by decide)).intro.intro.intro.proof

def boundGraph := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 (.generalize 255 rectangleBound))))

private def boundedMap : Rule (maps 253 254 255) (boundedBy 253 254 255) := by
  let Γ := [mem 36 253,maps 253 254 255]
  have h : Seq Γ (maps 253 254 255) := Seq.top.weak
  have y : Seq (shape::Γ) shape := Seq.top
  have e : Seq (shape::Γ) (query 253 37 38) :=
    Alpha.convert (Seq.witness 36 (Seq.pair (Seq.top.weak : Seq (shape::Γ) (mem 36 253))
      y.second)) (by decide)
  have a : Seq Γ (all 37 (all 38 (imp (query 253 37 38) (mem 38 255)))) :=
    Alpha.convert h.second (by decide)
  have u : Seq (shape::Γ) (mem 38 255) := a.weak.spec.spec.mp e
  have w := Seq.witness 37 (Seq.witness 38 (Seq.pair (Seq.pair y.first u) y.second))
  have z := (Height.unpack [37,38] w (by decide)).intro.mp (h.first.first.spec.mp Seq.top)
  exact (Seq.gen 36 z.intro (fresh (by decide))).intro.proof

private def estimate : Rule region
    (imp (bothHere 254 255) (imp (maps 253 254 255) (here 253))) := by
  have h : Seq [maps 253 254 255,bothHere 254 255,region] region := Seq.top.weak.weak
  have m := ((Seq.mp.liftTree rectangleBound).mp h).mp Seq.top.weak
  exact (m.mp ((Seq.mp.liftTree boundedMap).mp Seq.top)).intro.intro.intro.proof

def mapSmall := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 254 (.generalize 255 estimate))))

end LTF.UG2.Absolute
