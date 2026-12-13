import LTF.UG2.AbsBounds
import LTF.UG2.AbsTriple
import LTF.UG2.AbsLanguage
import LTF.UG2.AbsTarski
import LTF.UG2.AbsAgreement

/-! G14. Quantify over the actual internally natural arities. The
language and both truth sets are bounded before their tests are
relativized. The witnesses stay common to all the agreement clauses. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (num maps lang sat₀ sat₁ bundle tested)
open Relation (fresh)
open Natural (natAt)
open Relativize (together bounded)

set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

private def number : Rule num (natAt 6) :=
  Canonical.verified _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def numberRead : Rule model (reads num) := by
  have h : Seq [model] model := Seq.top
  have t : Seq [model] (reads (natAt 6)) := h.second.second.first.second.spec
  exact ((Seq.mp.liftTree (Canonical.verified (reads (natAt 6)) (reads num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp t).intro.proof

private def given := conj model (conj (bothHere 3 4) (here 5))
private def tables := ex 8 (ex 9 bundle)
private def request := ex 7 tables

private def data := conj given (bothHere 6 7)

private def bundleRead : Rule data (imp (bothHere 8 9) (reads bundle)) := by
  let Γ := [bothHere 8 9,data]
  have h : Seq Γ data := Seq.top.weak
  have t : Seq Γ (bothHere 8 9) := Seq.top
  have v := h.first.first
  have l := h.first.second.first
  have x : Seq Γ (objects 3) := Seq.pair h.second.first (Seq.pair l.first h.second.second)
  have y : Seq Γ (objects 4) := Seq.pair h.second.first (Seq.pair l.second h.second.second)
  have a := ((Seq.mp.liftTree languageRead).mp v).mp h.second
  have b := (((Seq.mp.liftTree sourceRead).mp v).mp x).mp t.first
  have c := (((Seq.mp.liftTree targetRead).mp v).mp y).mp t.second
  have g := (((Seq.mp.liftTree rawRead).mp v.first.first).mp l).mp
    (Seq.pair h.first.second.second h.second.first)
  have d := (g.mp h.second.second).mp t
  exact (together a (together b (together c d))).intro.intro.proof

private def pairBound : Rule data (imp bundle (bothHere 8 9)) := by
  let Γ := [bundle,data]
  have h : Seq Γ data := Seq.top.weak
  have t : Seq Γ bundle := Seq.top
  have v := h.first.first
  have l := h.first.second.first
  have x : Seq Γ (objects 3) := Seq.pair h.second.first (Seq.pair l.first h.second.second)
  have y : Seq Γ (objects 4) := Seq.pair h.second.first (Seq.pair l.second h.second.second)
  have a := (((Seq.mp.liftTree leftBound).mp v).mp x).mp t.second.first
  have b := (((Seq.mp.liftTree rightBound).mp v).mp y).mp t.second.second.first
  exact (Seq.pair a b).intro.intro.proof

private def tableRead : Rule data (reads tables) := by
  have h : Seq [data] data := Seq.top
  have a : Seq [bundle,data] (bothHere 8 9) :=
    ((Seq.mp.liftTree pairBound).mp h.weak).mp Seq.top
  have b : Seq [bothHere 8 9,data] (reads bundle) :=
    ((Seq.mp.liftTree bundleRead).mp h.weak).mp Seq.top
  exact (twoEx 8 9 (fresh (by decide +kernel)) (fresh (by decide +kernel))
    (by decide) a b).intro.proof

private def firstBound : Rule model (imp num (imp tables (here 7))) := by
  let Γ := [bundle,num,model]
  have h : Seq Γ model := Seq.top.weak.weak
  have n : Seq Γ (natAt 6) := (Seq.mp.liftTree number).mp Seq.top.weak
  have d := (((Seq.mp.liftTree languageBound).mp h).mp n).mp
    (Seq.top : Seq Γ bundle).first
  exact (Height.unpack [8,9] d (by decide +kernel)).intro.intro.intro.proof

private def requestRead : Rule given (imp num (reads request)) := by
  let Γ := [num,given]
  have h : Seq Γ given := Seq.top.weak
  have n : Seq Γ (natAt 6) := (Seq.mp.liftTree number).mp Seq.top
  have i := ((Seq.mp.liftTree admits).mp h.first).mp n
  have a : Seq (tables::Γ) (here 7) :=
    (((Seq.mp.liftTree firstBound).mp h.first.weak).mp Seq.top.weak).mp Seq.top
  have b : Seq (here 7::Γ) (reads tables) :=
    (Seq.mp.liftTree tableRead).mp (Seq.pair h.weak (Seq.pair i.weak Seq.top))
  exact (oneEx 7 (fresh (by decide +kernel)) a b).intro.intro.proof

private def testRead : Rule given (reads tested) := by
  have h : Seq [given] given := Seq.top
  have n : Seq [num,given] (natAt 6) := (Seq.mp.liftTree number).mp Seq.top
  have d := ((Seq.mp.liftTree admits).mp h.first.weak).mp n
  have a : Seq [here 6,given] (reads num) := (Seq.mp.liftTree numberRead).mp h.first.weak
  have b : Seq [num,given] (reads request) :=
    ((Seq.mp.liftTree requestRead).mp h.weak).mp Seq.top
  exact (bounded 6 (fresh (by decide +kernel)) d a b).intro.proof

private def sends := OpenB.read (LTF.B.EmbeddingFormula.mapsTo (5 : Fin 6) 3 4)
private def sendRead : Rule given (reads sends) := by
  have h : Seq [given] given := Seq.top
  have d : Seq [given] (reads (maps 5 3 4)) :=
    (((Seq.mp.liftTree (((mapRead.inst 5 (by decide)).inst 3 (by decide)).inst 4
      (by decide)).proof).mp h.first.first.first).mp h.second.second).mp h.second.first
  exact ((Seq.mp.liftTree (Canonical.verified (reads (maps 5 3 4)) (reads sends)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp d).intro.proof

def elementRead : Rule model (imp (bothHere 3 4) (imp (here 5) (reads OpenB.elementary))) := by
  have h : Seq [here 5,bothHere 3 4,model] given :=
    Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have m := (Seq.mp.liftTree sendRead).mp h
  have t := (Seq.mp.liftTree testRead).mp h
  exact (together m t).intro.intro.intro.proof

private def oneTable := conj lang sat₀
private def hasTable := ex 7 (ex 8 oneTable)
private def singleTest := all 6 (imp num hasTable)

private def oneTableReadAtNumber : Rule model (imp (here 3) (imp num (reads hasTable))) := by
  let Γ := [num,here 3,model]
  have h : Seq Γ model := Seq.top.weak.weak
  have v : Seq Γ (here 3) := Seq.top.weak
  have n : Seq Γ (natAt 6) := (Seq.mp.liftTree number).mp Seq.top
  have i := ((Seq.mp.liftTree admits).mp h).mp n
  have p : Seq (oneTable::Γ) oneTable := Seq.top
  have f := (((Seq.mp.liftTree languageBound).mp h.weak).mp n.weak).mp p.first
  have q : Seq (oneTable::Γ) (objects 3) := Seq.pair i.weak (Seq.pair v.weak f)
  have r := (((Seq.mp.liftTree leftBound).mp h.weak).mp q).mp p.second
  have t : Seq (bothHere 7 8::Γ) (bothHere 7 8) := Seq.top
  have a := ((Seq.mp.liftTree languageRead).mp h.weak).mp (Seq.pair i.weak t.first)
  have b := (((Seq.mp.liftTree sourceRead).mp h.weak).mp
    (Seq.pair i.weak (Seq.pair v.weak t.first))).mp t.second
  exact (twoEx 7 8 (fresh (by decide +kernel)) (fresh (by decide +kernel)) (by decide)
    (Seq.pair f r) (together a b)).intro.intro.intro.proof

private def allLengths : Rule model (imp (here 3) (reads singleTest)) := by
  let Γ := [here 3,model]
  have h : Seq Γ model := Seq.top.weak
  have n : Seq (num::Γ) (natAt 6) := (Seq.mp.liftTree number).mp Seq.top
  have d := ((Seq.mp.liftTree admits).mp h.weak).mp n
  have a : Seq (here 6::Γ) (reads num) := (Seq.mp.liftTree numberRead).mp h.weak
  have b : Seq (num::Γ) (reads hasTable) :=
    (((Seq.mp.liftTree oneTableReadAtNumber).mp h.weak).mp Seq.top.weak).mp Seq.top
  exact (bounded 6 (fresh (by decide +kernel)) d a b).intro.intro.proof

def truthRead : Rule model (imp (here 3) (reads (Small.truthOn 3))) := by
  have h : Seq [here 3,model] model := Seq.top.weak
  have a := ((Seq.mp.liftTree allLengths).mp h).mp Seq.top
  have t := Canonical.verified (reads singleTest) (reads (Small.truthOn 3))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ((Seq.mp.liftTree t).mp a).intro.intro.proof

end LTF.UG2.Absolute
