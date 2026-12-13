import LTF.C.GuardedGeometry

/-! Descend twice on the original rank hierarchy, retaining the actual
index at which the restriction is taken. -/
namespace LTF.C.Hilbert.C2.Geometry.LowerStage
open Formula LTF
open IdentityDiagonal (rankData)
open RankRule (H)
open EntryCanon (query)
open Descent (edge)
open OpenB (read)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def point := conj (Endpoint.rule H)
  (conj (Coordinate.total H 27) (query H 34 126))

private def lower : Tree (imp RankCompare.assumptions (imp RankCompare.big
    (imp (query H 34 126) (conj RankStages.stage (mem 126 30))))) := by
  let Γ := [query H 34 126,RankCompare.big,RankCompare.assumptions]
  have a : Seq Γ RankCompare.assumptions := Seq.top.weak.weak
  have b : Seq Γ RankCompare.big := Seq.top.weak
  have q : Seq Γ (query H 34 126) := Seq.top
  have f : Seq Γ (imp RankCompare.assumptions (imp point RankStages.stage)) :=
    (Seq.mp.liftTree (Tree.generalize 52 RankSquare.restrictGraph)).inst H (by decide +kernel)
  have d := (f.mp a).mp (Seq.pair b.first (Seq.pair b.second.second q))
  have m := ((Seq.mp.liftTree RankStages.bounded).mp b).mp (Seq.pair a.second.second q)
  exact (Seq.pair d m).intro.intro.intro.proof

def descend : Rule rankData (imp (mem 34 27)
    (ex 126 (conj RankStages.stage (mem 126 30)))) := by
  let Γ := [mem 34 27,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have i : Seq Γ (mem 34 27) := Seq.top
  have o := (Seq.mp.liftTree RankStages.orderProof).mp h
  have a : Seq Γ RankCompare.assumptions :=
    Seq.pair o.first (Seq.pair (o.second.first.spec.mp i) i)
  have d : Seq Γ (ex 126 (conj RankStages.stage (mem 126 30))) := by
    apply Seq.obtainEx ((Seq.mp.liftTree RankStages.getGraph).mp h) _
      (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := RankStages.graph::Γ
    have g : Seq Δ RankStages.graph := Seq.top
    have b : Seq Δ RankCompare.big :=
      Seq.pair g.first.first (Seq.pair g.first.second.first g.second)
    have u : Seq Δ (imp (mem 34 27) (ex 37 (query H 34 37))) :=
      g.first.second.second.inst 34 (by decide)
    have e : Seq Δ (ex 126 (query H 34 126)) := Alpha.convert (u.mp i.weak) (by decide)
    have k := ((Seq.mp.liftTree lower).mp a.weak).mp b
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 126 (k.weak.mp Seq.top)
  exact d.intro.intro.proof

def stageAt (i v : Fin 100) := read (B.EmbeddingFormula.rankStage i v)
def dataAt (i v : Fin 100) := conj (read (B.EmbeddingFormula.limit i)) (stageAt i v)
private def found (i v : Nat) := ex 126 (conj (ex 51 (ex 53
  (conj (succAt i 51) (conj (conj Truncated.clean (Coordinate.total 53 51))
    (conj (query 53 i 126) (Endpoint.rule 53)))))) (mem 126 v))
private def general := Tree.generalize 27 (Tree.generalize 30 (Tree.generalize 34 descend))

def upper := conj (stageAt 90 91) (mem 91 84)
def inner := conj (stageAt 27 30) (mem 30 91)

def high : Rule (dataAt 82 84) (imp (mem 90 82) (ex 91 upper)) := by
  let Γ := [mem 90 82,dataAt 82 84]
  have v : Seq Γ (imp (dataAt 82 84) (imp (mem 90 82) (found 90 84))) :=
    (((Seq.mp.liftTree general).inst 82 (by decide +kernel)).inst 84 (by decide +kernel)).inst
      90 (by decide +kernel)
  have e := Alpha.sound 96 (found 90 84) (ex 91 upper) (by decide +kernel)
  exact ((Seq.mp.liftTree e).mp ((v.mp Seq.top.weak).mp Seq.top)).intro.intro.proof

def low : Rule (dataAt 90 91) (imp (mem 27 90) (ex 30 inner)) := by
  let Γ := [mem 27 90,dataAt 90 91]
  have v : Seq Γ (imp (dataAt 90 91) (imp (mem 27 90) (found 27 91))) :=
    (((Seq.mp.liftTree general).inst 90 (by decide +kernel)).inst 91 (by decide +kernel)).inst
      27 (by decide +kernel)
  have e := Alpha.sound 96 (found 27 91) (ex 30 inner) (by decide +kernel)
  exact ((Seq.mp.liftTree e).mp ((v.mp Seq.top.weak).mp Seq.top)).intro.intro.proof

private def upperIndex : Rule seed (mem 90 82) := by
  have h : Seq [seed] seed := Seq.top
  have t : Seq [seed] chain := h.second.second.second.first
  have a : Seq [seed] last := h.second.second.second.second
  have s : Seq [seed] (all 36 (all 37 (imp (query 87 36 37) (mem 37 82)))) :=
    Alpha.convert t.first.second (by decide +kernel)
  have r : Seq [seed] (imp (query 87 81 90) (mem 90 82)) :=
    (s.inst 81 (by decide)).inst 90 (by decide)
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have f : Seq [seed] (iff (query 87 81 90) (edge 87 81 90)) :=
    (((Seq.mp.liftTree g).inst 87 (by decide)).inst 81 (by decide)).inst 90 (by decide)
  exact (r.mp (f.second.mp a.second.second.first)).intro.proof

def build : Rule (conj seed limits) (Height.block [30,91] layered) := by
  let p := conj seed limits
  have h : Seq [p] p := Seq.top
  have r : Seq [p] ranks := h.first.second.first
  have a : Seq [p] last := h.first.second.second.second.second
  have t : Seq [p] (dataAt 82 84) := Seq.pair r.first r.second.second.second.second.first
  have k := (Seq.mp.liftTree upperIndex).mp h.first
  have y := ((Seq.mp.liftTree high).mp t).mp k
  have d : Seq [p] (ex 30 (ex 91 layered)) := by
    apply Seq.obtainEx y _ (fresh (by decide +kernel)) (by decide +kernel)
    have b : Seq [upper,p] upper := Seq.top
    have v : Seq [upper,p] (dataAt 90 91) := Seq.pair h.second.second.second.weak b.first
    have x := ((Seq.mp.liftTree low).mp v).mp a.second.second.second.second.first.weak
    apply Seq.obtainEx x _ (fresh (by decide +kernel)) (by decide +kernel)
    have c : Seq [inner,upper,p] inner := Seq.top
    have l : Seq [inner,upper,p] levels := Seq.pair c.first
      (Seq.pair b.first.weak (Seq.pair c.second b.second.weak))
    exact Seq.witness 30 (Seq.witness 91
      (Seq.pair h.first.weak.weak (Seq.pair h.second.weak.weak l)))
  exact d.intro.proof

end LTF.C.Hilbert.C2.Geometry.LowerStage

namespace LTF.C.Hilbert.C2.Geometry
open Formula

def levelsAt : Rule (conj seed limits) (Height.block [30,91] layered) := LowerStage.build

#check levelsAt
#print axioms levelsAt
end LTF.C.Hilbert.C2.Geometry
