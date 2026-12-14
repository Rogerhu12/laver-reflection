import LTF.C.LimitProof
import LTF.C.FirstDiagonal
import LTF.C.NestedDiagonal

namespace LTF.C.Hilbert.C2.Geometry.DiagonalSeed
open LTF Formula
open Descent (edge)
open EntryCanon (query)
open Right (earlier)
open NestedDiagonal (diag)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def below (s a : Nat) := ex 55 (conj (mem 55 a) (diag s 55))

def observes (s a t b : Nat) := conj (iff (diag s a) (diag t b))
  (iff (ex 55 (conj (mem 55 a) (diag s 55)))
    (ex 55 (conj (mem 55 b) (diag t 55))))

private def test (f : Nat) := all 32 (all 14 (all 33 (all 16
  (imp (conj (edge f 32 33) (edge f 14 16)) (observes 32 14 33 16)))))

private def diagonalRule {Γ : List Formula} :
    Seq Γ (all 50 (all 51 (iff (edge 50 51 51) (diag 50 51)))) :=
  Seq.mp.liftTree (.generalize 50 (.generalize 51 NestedDiagonal.read))

private def existsAt {Γ : List Formula} {p : Formula} {i : Nat}
    (v : Nat) (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) :
    Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

private def absence : Tree (iff (earlier 50 51) (neg (below 50 51))) := by
  have a : Seq [earlier 50 51] (neg (below 50 51)) := by
    let Γ := [earlier 50 51]
    let p := conj (mem 55 51) (diag 50 55)
    have h : Seq Γ (earlier 50 51) := Seq.top
    have r : Seq Γ (iff (edge 50 55 55) (diag 50 55)) :=
      (diagonalRule.spec).inst 55 (by decide)
    have x : Seq (p::Γ) p := Seq.top
    have n := (h.inst 55 (by decide)).weak.mp x.first
    have d := Seq.deny (r.second.weak.mp x.second) n
    have k := Seq.gen 55 d (fresh (by decide))
    exact Seq.deny k.weak Seq.top
  have b : Seq [neg (below 50 51)] (earlier 50 51) := by
    let Γ := [neg (below 50 51)]
    have h : Seq Γ (neg (below 50 51)) := Seq.top
    have r : Seq Γ (iff (edge 50 17 17) (diag 50 17)) :=
      (diagonalRule.spec).inst 17 (by decide)
    have z : Seq (edge 50 17 17::mem 17 51::Γ) (below 50 51) :=
      existsAt 17 (Seq.pair Seq.top.weak (r.first.weak.weak.mp Seq.top)) (by decide)
    exact Seq.gen 17 (Seq.deny z h.weak.weak).intro (fresh (by decide))
  exact (Seq.pair a.intro b.intro).proof

private def absenceRule {Γ : List Formula} :
    Seq Γ (all 50 (all 51 (iff (earlier 50 51) (neg (below 50 51))))) :=
  Seq.mp.liftTree (.generalize 50 (.generalize 51 absence))

private def onEdges
    (testTransfer : Rule LimitCodes.assumptions
      (imp Coordinate.graphs (observes 31 32 41 42))) :
    Rule LimitCodes.assumptions (test 5) := by
  let e := conj (edge 5 31 41) (edge 5 32 42)
  let Γ := [e,LimitCodes.assumptions]
  have h : Seq Γ LimitCodes.assumptions := Seq.top.weak
  have a : Seq Γ e := Seq.top
  have t := (entryRule (Γ:=Γ)).inst 5 (by decide)
  have x : Seq Γ (iff (query 5 31 41) (edge 5 31 41)) :=
    (t.inst 31 (by decide)).inst 41 (by decide)
  have y : Seq Γ (iff (query 5 32 42) (edge 5 32 42)) :=
    (t.inst 32 (by decide)).inst 42 (by decide)
  have d := ((Seq.mp.liftTree testTransfer).mp h).mp
    (Seq.pair (x.second.mp a.first) (y.second.mp a.second))
  have u := Seq.gen 42 d.intro (fresh (by decide +kernel))
  have v := Seq.gen 41 u (fresh (by decide +kernel))
  have w := Seq.gen 32 v (fresh (by decide +kernel))
  have z := Seq.gen 31 w (fresh (by decide +kernel))
  have k : Seq [LimitCodes.assumptions] (test 5) :=
    Alpha.convert z (by decide +kernel)
  exact k.intro.proof

private def base := ((OpenB.elementary.change 5 86).change 3 84).change 4 85
private def full := OpenB.read (B.EmbeddingFormula.elementary (86 : Fin 100) 84 85)

private def changeBase : Rule full base :=
  FastAlpha.convert 256 full base (by decide +kernel)

private def useBase
    (testTransfer : Rule LimitCodes.assumptions
      (imp Coordinate.graphs (observes 31 32 41 42))) :
    Rule (conj base (conj (transitive 84) (transitive 85))) (test 86) := by
  let t := Tree.generalize 5 (Tree.generalize 3 (Tree.generalize 4 (onEdges testTransfer)))
  have w : Seq [] (imp (conj base (conj (transitive 84) (transitive 85))) (test 86)) :=
    (((Seq.mp.liftTree t).inst 86 (by decide +kernel)).inst 84 (by decide +kernel)).inst
      85 (by decide +kernel)
  exact w.proof

private def higher : Rule (LowerStage.dataAt 83 85) (transitive 85) := by
  let g := Tree.generalize 82 (Tree.generalize 84 MapRestriction.trans)
  have v : Seq [LowerStage.dataAt 83 85]
      (imp (LowerStage.dataAt 83 85) (Endpoint.trans 85)) :=
    ((Seq.mp.liftTree g).inst 83 (by decide +kernel)).inst 85 (by decide +kernel)
  exact (Alpha.convert (v.mp Seq.top) (q:=transitive 85) (by decide)).intro.proof

private def readTests
    (testTransfer : Rule LimitCodes.assumptions
      (imp Coordinate.graphs (observes 31 32 41 42))) :
    Rule seed (test 86) := by
  have h : Seq [seed] seed := Seq.top
  have a := h.second.first
  have l := (Seq.mp.liftTree MapRestriction.trans).mp
    (Seq.pair a.first a.second.second.second.second.first)
  have r := (Seq.mp.liftTree higher).mp
    (Seq.pair a.second.first a.second.second.second.second.second)
  have x : Seq [seed] (transitive 84) := Alpha.convert l (by decide)
  have e := (Seq.mp.liftTree changeBase).mp h.second.second.first
  exact ((Seq.mp.liftTree (useBase testTransfer)).mp
    (Seq.pair e (Seq.pair x r))).intro.proof

private def firstTests : Rule (test 86) FirstDiagonal.tests := by
  let Γ := [edge 86 32 33,edge 86 14 16,test 86]
  have h : Seq Γ (test 86) := Seq.top.weak.weak
  have x : Seq Γ (edge 86 14 16) := Seq.top.weak
  have y : Seq Γ (edge 86 32 33) := Seq.top
  have o := h.spec.spec.spec.spec.mp (Seq.pair y x)
  have a : Seq Γ (iff (edge 32 14 14) (diag 32 14)) :=
    ((diagonalRule (Γ:=Γ)).inst 32 (by decide)).inst 14 (by decide)
  have b : Seq Γ (iff (edge 33 16 16) (diag 33 16)) :=
    ((diagonalRule (Γ:=Γ)).inst 33 (by decide)).inst 16 (by decide)
  have l : Seq Γ (iff (earlier 32 14) (neg (below 32 14))) :=
    ((absenceRule (Γ:=Γ)).inst 32 (by decide)).inst 14 (by decide)
  have r : Seq Γ (iff (earlier 33 16) (neg (below 33 16))) :=
    ((absenceRule (Γ:=Γ)).inst 33 (by decide)).inst 16 (by decide)
  have p : Seq Γ (imp (edge 32 14 14) (edge 33 16 16)) :=
    Seq.intro (b.second.weak.mp (o.first.first.weak.mp (a.first.weak.mp Seq.top)))
  have q : Seq Γ (imp (earlier 32 14) (earlier 33 16)) := by
    have n : Seq (earlier 32 14::Γ) (neg (below 32 14)) := l.first.weak.mp Seq.top
    have k : Seq (earlier 32 14::Γ) (neg (below 33 16)) :=
      Seq.deny (o.second.second.weak.weak.mp Seq.top) n.weak
    exact Seq.intro (r.second.weak.mp k)
  have d : Seq Γ FirstDiagonal.point := Seq.pair p q
  have u := Seq.gen 33 d.intro.intro (fresh (by decide))
  have v := Seq.gen 32 u (fresh (by decide))
  have w := Seq.gen 16 v (fresh (by decide))
  exact (Seq.gen 14 w (fresh (by decide))).intro.proof

def build
    (testTransfer : Rule LimitCodes.assumptions
      (imp Coordinate.graphs (observes 31 32 41 42))) :
    Rule seed FirstDiagonal.tests := by
  have h : Seq [seed] (test 86) := ⟨readTests testTransfer⟩
  exact ((Seq.mp.liftTree firstTests).mp h).intro.proof

#check build
#print axioms build
end LTF.C.Hilbert.C2.Geometry.DiagonalSeed
