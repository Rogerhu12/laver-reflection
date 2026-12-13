import LTF.C.IterationClosure
import LTF.C.IterationFunctions
import LTF.C.IterationBack
import LTF.C.IterationUnique
import LTF.C.IterationDomain
import LTF.C.IterationPrefix

namespace LTF.C.Hilbert.C2.Geometry.Iteration.Build
open Formula Ordered
open EntryCanon (query)
open Descent (edge)
open Stage (g elt)
open Statement (inductiveAtZero)
set_option maxRecDepth 8192

private theorem freshBuild {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

open Descent (X)
open Least (naturalSet)
def input := conj naturalSet (conj (elt g) (functionAt 22))
def patternAt := conj input Least.present
def partialData := conj initialQ (conj Orbit.indices (backAt 55 22))
def asLeft := conj initialQ (conj Orbit.indices (conj Orbit.values Orbit.recurrence))

private def extract : Rule patternAt (conj partialData recurrenceData) := by
  have p : Seq [patternAt] patternAt := Seq.top
  have u := p.first.second
  have f := u.second
  have h : Seq [patternAt] Closure.source := Seq.pair u.first (Seq.pair f.second.first p.second)
  have c := (Seq.mp.liftTree Closure.closedQ).mp h
  have v := ((Seq.mp.liftTree Closure.unfoldQ).mp h).mp p.first.first
  have m := (Seq.mp.liftTree Closure.range).mp p.second
  have a := (Seq.mp.liftTree initial).mp (Seq.pair c.first v)
  have b := (Seq.mp.liftTree back).mp v
  have w : Seq [patternAt] Domain.source := Seq.pair c.first
    (Seq.pair c.second (Seq.pair m f.first))
  have i := (Seq.mp.liftTree Domain.indices).mp w
  have r : Seq [patternAt] recurrenceData := Seq.pair a
    (Seq.pair b (Seq.pair c.second (Seq.pair m f.second.second)))
  exact (Seq.pair (Seq.pair a (Seq.pair i b)) r).intro.proof

private def full : Rule patternAt (ex X asLeft) := by
  have u : Seq [patternAt] (conj partialData recurrenceData) := ⟨extract⟩
  have z := (Seq.mp.liftTree recurrence).mp u.second
  have x := (Seq.mp.liftTree Domain.values).mp u.second.second.second.second.first
  have d : Seq [patternAt] (ex X asLeft) := by
    apply Seq.obtainEx x _ (freshBuild (by decide +kernel)) (by decide)
    exact Seq.witness X (Seq.pair u.first.first.weak
      (Seq.pair u.first.second.first.weak (Seq.pair Seq.top z.weak)))
  exact d.intro.proof

def graph : Rule input (ex 55 (conj (ex X asLeft) partialData)) := by
  have p : Seq [input] input := Seq.top
  have t := (Seq.mp.liftTree Least.build).mp p.first
  have d : Seq [input] (ex 55 (conj (ex X asLeft) partialData)) := by
    apply Seq.obtainEx t _ (freshBuild (by decide +kernel)) (by decide +kernel)
    have h : Seq [Least.present,input] patternAt := Seq.pair p.weak Seq.top
    exact Seq.witness 55 (Seq.pair ((Seq.mp.liftTree full).mp h) ((Seq.mp.liftTree extract).mp h).first)
  exact d.intro.proof

private def rightGraph : Rule input (ex 55 partialData) := by
  have h : Seq [input] (ex 55 (conj (ex X asLeft) partialData)) := ⟨graph⟩
  have v : Seq [input] (ex 55 partialData) := by
    apply Seq.obtainEx h _ (freshBuild (by decide)) (by decide)
    exact Seq.witness 55 Seq.top.second
  exact v.intro.proof

def inductionSet : Rule selected (ex 60 naturalSet) := by
  have p : Seq [selected] selected := Seq.top
  have l : Seq [selected] limits := p.first.first.first.first.first.first.first.first.second.first
  have x : Seq [selected] (ex 60 (conj (mem 60 27) naturalSet)) :=
    Alpha.convert l.second.first (by decide +kernel)
  have h : Seq [selected] (ex 60 naturalSet) := by
    apply Seq.obtainEx x _ (freshBuild (by decide +kernel)) (by decide)
    exact Seq.witness 60 Seq.top.second
  exact h.intro.proof

private def rowInput := conj naturalSet (conj (elt g) (functionAt 54))
private def pInit := all 4 (imp (vacuous 4) (conj (edge Right.P 4 g)
  (all 15 (imp (edge Right.P 4 15) (eq 15 g)))))
private def pInd := all 0 (iff inductiveAtZero (ex 3 (edge Right.P 0 3)))
private def asRight := conj pInit (conj pInd Right.powers)
private def atP : Rule rowInput (ex Right.P asRight) := by
  have a : Seq [] (imp rowInput (ex 55 (partialData.change 22 54))) :=
    (Seq.mp.liftTree (Tree.generalize 22 rightGraph)).inst 54 (by decide +kernel)
  exact (Alpha.convert a (q:=imp rowInput (ex Right.P asRight)) (by decide +kernel)).proof

private def allP : Rule leftGraphs (ex Right.P prefixP) := by
  have p : Seq [leftGraphs] leftGraphs := Seq.top
  have c := (Seq.mp.liftTree carrierLeft).mp p
  have n : Seq [leftGraphs] inductiveAtZero := c.first.first.first.first.first.first.first
  have g0 := (Seq.mp.liftTree generator).mp c
  have f := (Seq.mp.liftTree rowFunction).mp p
  have u := (Seq.mp.liftTree inductionSet).mp p.first
  have y : Seq [leftGraphs] (ex Right.P prefixP) := by
    apply Seq.obtainEx u _ (freshBuild (by decide +kernel)) (by decide)
    have x : Seq [naturalSet,leftGraphs] rowInput := Seq.pair Seq.top (Seq.pair g0.weak f.weak)
    apply Seq.obtainEx ((Seq.mp.liftTree atP).mp x) _ (freshBuild (by decide +kernel)) (by decide)
    have h : Seq [asRight,naturalSet,leftGraphs] asRight := Seq.top
    have k : Seq [asRight,naturalSet,leftGraphs] (ex 15 (edge Right.P 0 15)) :=
      Alpha.convert (h.second.first.spec.first.mp n.weak.weak) (by decide)
    exact Seq.witness Right.P (Seq.pair h.first (Seq.pair h.second.second k))
  exact y.intro.proof

def buildP : Rule leftGraphs (Height.block [Right.U,Right.P] powers) := by
  have p : Seq [leftGraphs] leftGraphs := Seq.top
  have t : Seq [leftGraphs] (ex Right.P prefixP) := ⟨allP⟩
  have d : Seq [leftGraphs] (ex Right.U (ex Right.P powers)) := by
    apply Seq.obtainEx (Seq.mp.liftTree Prefix.build) _ (freshBuild (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx t.weak _ (freshBuild (by decide +kernel)) (by decide +kernel)
    exact Seq.witness Right.U (Seq.witness Right.P (Seq.pair p.weak.weak (Seq.pair Seq.top.weak Seq.top)))
  exact d.intro.proof

def buildQ : Rule selected (Height.block [Right.L,Orbit.Q,X] leftGraphs) := by
  have p : Seq [selected] selected := Seq.top
  have g0 := ((Seq.mp.liftTree selectedFacts).mp p).second
  have f := (Seq.mp.liftTree columnFunction).mp p
  have t := (Seq.mp.liftTree fullRowAt).mp p
  have u := (Seq.mp.liftTree inductionSet).mp p
  have d : Seq [selected] (Height.block [Right.L,Orbit.Q,X] leftGraphs) := by
    apply Seq.obtainEx u _ (freshBuild (by decide +kernel)) (by decide +kernel)
    have x : Seq [naturalSet,selected] input := Seq.pair Seq.top (Seq.pair g0.weak f.weak)
    apply Seq.obtainEx ((Seq.mp.liftTree graph).mp x) _ (freshBuild (by decide +kernel)) (by decide +kernel)
    let Γ := [conj (ex X asLeft) partialData,naturalSet,selected]
    have a : Seq Γ (conj (ex X asLeft) partialData) := Seq.top
    apply Seq.obtainEx a.first _ (freshBuild (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx t.weak.weak.weak _ (freshBuild (by decide +kernel)) (by decide +kernel)
    have b : Seq (fullRow::asLeft::Γ) leftGraphs :=
      Seq.pair p.weak.weak.weak.weak (Seq.pair Seq.top Seq.top.weak)
    exact Seq.witness Right.L (Seq.witness Orbit.Q (Seq.witness X b))
  exact d.intro.proof

#check buildP
#print axioms buildP
#check buildQ
#print axioms buildQ
end LTF.C.Hilbert.C2.Geometry.Iteration.Build
