import LTF.UG2.AbsCriterion

/-! G14. Certificate subproofs and consumption

* Transfer of small witnesses (300 lines, split above 600).
  `Small.reflectWitness` and `Small.relative` apply the fixed formula
  transfer, using an identity inclusion and the actual comparison map.
* Relativized quantifiers, pairs and functions (390/780).
  `mapRead` and `mapSmall` bound all internal assignment graphs.
* Syntax and table bounds (660/1320). `languageBound`, `leftBound`
  and `rightBound` work for every internal arity.
* Constructors, language and truth (750/1500). `genRead`,
  `languageRead`, `sourceRead` and `targetRead` supply the clauses
  used by `elementRead` and `truthRead`.
* Transfer of the complete certificate (420/840). `candidateRead`,
  `comparisonsRead` and `highRead` join the comparison at a lower cut
  to the level, cut and trace tests on the same graph.

Enter the relative formula over eta using the actual small
witnesses. At the image recover the same unrestricted certificate
whose parameters were fixed by the five entries of F. -/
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
open Geometry (layered)
open Height (D i V j K small)
open Small (actual inputs locations observations)

set_option maxHeartbeats 40000000

private def eta : Rule layered (structureAt.change 250 91) := by
  let p := rankData.change 250 91
  let z := conj (OpenB.read (LTF.B.EmbeddingFormula.limit (90 : Fin 100)))
    (OpenB.read (LTF.B.EmbeddingFormula.rankStage (90 : Fin 100) 91))
  have h : Seq [layered] layered := Seq.top
  have a : Seq [layered] z := Seq.pair h.second.first.second.second h.second.second.second.first
  have b : Seq [layered] (p.change 201 90) :=
    alphaCast a (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t : Seq [all 201 (neg p),layered] (all 201 (neg p)) := Seq.top
  exact (Seq.deny b.weak (t.inst 90 (by decide +kernel))).intro.proof

private def image : Rule actual (structureAt.change 250 290) := by
  let p := rankData.change 250 290
  have h : Seq [actual] actual := Seq.top
  have a := Seq.pair h.first.second.first h.first.second.second.first
  have b : Seq [actual] (p.change 201 1) :=
    alphaCast a (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t : Seq [all 201 (neg p),actual] (all 201 (neg p)) := Seq.top
  exact (Seq.deny b.weak (t.inst 1 (by decide +kernel))).intro.proof

def lower : Rule (conj layered (room 91))
    (imp inputs (imp (Small.body 91) (Small.inside 91))) := by
  let Γ := [Small.body 91,inputs,conj layered (room 91)]
  have h : Seq Γ (conj layered (room 91)) := Seq.top.weak.weak
  have d : Seq Γ inputs := Seq.top.weak
  have b : Seq Γ (Small.body 91) := Seq.top
  have u : Seq Γ (raw.change 250 91) :=
    Seq.pair h.second (Seq.pair h.first ((Seq.mp.liftTree eta).mp h.first))
  have f := (h.second.first.first.first.inst D (by decide)).mp h.second.second.second
  have p : Seq Γ (starts 91) := Seq.pair ((f.inst 116 (by decide)).mp d.first)
    (Seq.pair ((f.inst 117 (by decide)).mp d.second.first)
      (Seq.pair b.first (Seq.pair b.second.first ((f.inst 118 (by decide)).mp d.second.second))))
  have y := (((Seq.mp.liftTree fromLarge).mp u).mp p).first.mp b.second.second
  exact (Seq.pair b.first (Seq.pair b.second.first y)).intro.intro.intro.proof

def mapped : Rule actual (imp locations (imp observations (targets 290))) := by
  let Γ := [observations,locations,actual]
  have h : Seq Γ actual := Seq.top.weak.weak
  have e := (((Seq.mp.liftTree Small.observed).mp h).mp Seq.top.weak).mp Seq.top
  have f : Seq Γ (AtomicClause.maps 108 D 290) :=
    alphaCast h.first.second.second.second.first.first
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have x := e.first.second
  have y := e.second.second
  have a0 := ((f.second.inst 116 (by decide)).inst i (by decide)).mp x.first
  have a1 := ((f.second.inst 117 (by decide)).inst V (by decide)).mp x.second.first
  have range : Seq Γ (all small (all j (imp (query 108 small j) (mem j 290)))) :=
    Alpha.convert f.second (by decide)
  have a2 := range.spec.spec.mp x.second.second.first
  have a3 := ((f.second.inst 119 (by decide)).inst K (by decide)).mp x.second.second.second
  have a4 := ((f.second.inst 118 (by decide)).inst Height.B (by decide)).mp y.second.first
  have t : Seq Γ (targets 290) := Seq.pair a0 (Seq.pair a1 (Seq.pair a2 (Seq.pair a3 a4)))
  exact t.intro.intro.intro.proof

def liftContext := conj layered (conj actual (room 290))

def upper : Rule liftContext (imp locations (imp observations
    (imp (rel 290 Small.high) Small.high))) := by
  let Γ := [observations,locations,liftContext]
  have h : Seq Γ liftContext := Seq.top.weak.weak
  have a := h.second.first
  have m : Seq Γ (raw.change 250 290) :=
    Seq.pair h.second.second (Seq.pair h.first ((Seq.mp.liftTree image).mp a))
  have k := (((Seq.mp.liftTree mapped).mp a).mp Seq.top.weak).mp Seq.top
  exact (((Seq.mp.liftTree atImage).mp m).mp k).second.intro.intro.intro.proof

def lifted : Rule liftContext (imp locations (imp observations
    (imp (rel D Small.low) Small.high))) := by
  let Γ := [rel D Small.low,observations,locations,liftContext]
  have h : Seq Γ liftContext := Seq.top.weak.weak.weak
  have y := (((Seq.mp.liftTree upper).mp h).mp Seq.top.weak.weak).mp Seq.top.weak
  have f := (((Seq.mp.liftTree Small.relative).mp h.second.first).mp Seq.top.weak.weak).mp Seq.top.weak
  exact (y.mp (f.mp Seq.top)).intro.intro.intro.intro.proof

#check lower
#check lifted
#print axioms lower
#print axioms lifted

end LTF.UG2.Absolute
