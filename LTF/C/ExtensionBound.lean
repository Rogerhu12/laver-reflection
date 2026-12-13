import LTF.C.GeometryLevels
import LTF.C.RankOutside

namespace LTF.C.Hilbert.C2.Geometry.Extension
open Formula Ordered
open EntryCanon (query)
open Descent (edge)
open Stage (elt mul)
open CommonRank (acts)
open IdentityDiagonal (rankData)
open CutSet (power)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-! A common small bound for adjoining the endpoint gamma ↦ eta
to a map from D to V_eta. One power bound on V_eta includes V_eta's
elements, gamma and eta. Two more suffice for all their pairs. -/
open LTF RankPower
open RankRule (sub)
open Height (D gamma)
open LowerStage (dataAt)
def topPowers := RankPower.result.change 31 84
def topSubsets := LevelSubset.result.change 31 84
def inside := all 34 (imp (mem 34 90) (mem 34 91))
def frameData := conj topPowers (conj topSubsets (conj (Endpoint.trans 91)
  (conj inside (conj (mem D 91) (conj (mem 27 90) (mem 91 84))))))

def facts : Rule layered frameData := by
  have h : Seq [layered] layered := Seq.top
  have a : Seq [layered] ranks := h.first.second.first
  have d := h.second.second
  have p : Seq [layered] (dataAt 82 84) := Seq.pair a.first a.second.second.second.second.first
  have q : Seq [layered] (dataAt 90 91) := Seq.pair h.second.first.second.second d.second.first
  let l := Tree.generalize 27 (Tree.generalize 30 RankRange.closure)
  have w : Seq [layered] (imp (dataAt 82 84) (conj topPowers topSubsets)) :=
    ((Seq.mp.liftTree l).inst 82 (by decide +kernel)).inst 84 (by decide +kernel)
  let f := Tree.generalize 27 (Tree.generalize 30 IdentityDiagonal.level)
  have i : Seq [layered] (imp (dataAt 90 91) inside) :=
    ((Seq.mp.liftTree f).inst 90 (by decide +kernel)).inst 91 (by decide +kernel)
  let g := Tree.generalize 27 (Tree.generalize 30 CoordinateSet.trans)
  have t : Seq [layered] (imp (dataAt 90 91) (Endpoint.trans 91)) :=
    ((Seq.mp.liftTree g).inst 90 (by decide +kernel)).inst 91 (by decide +kernel)
  have b := w.mp p
  have v := h.first.second.second.second.second.second.second.second.second.first
  exact (Seq.pair b.first (Seq.pair b.second (Seq.pair (t.mp q)
    (Seq.pair (i.mp q) (Seq.pair d.second.second.first
    (Seq.pair v d.second.second.second)))))).intro.proof

def box := all 42 (all 43 (imp (conj (mem 42 60) (mem 43 60)) (query 62 42 43)))
def includes := conj (all 110 (imp (mem 110 91) (mem 110 60))) (conj (mem 27 60) (mem 90 60))
def envelope := conj (mem 62 84) (conj box includes)
private def level := conj (mem 60 84) (RankPower.cover 91 60)

private def embed : Rule frameData (imp level includes) := by
  let Γ := [level,frameData]
  have h : Seq Γ frameData := Seq.top.weak
  have p : Seq Γ level := Seq.top
  have r := h.second.second
  have a : Seq Γ (imp (mem 110 91) (all 41 (imp (mem 41 110) (mem 41 91)))) :=
    r.first.inst 110 (by decide)
  have s : Seq Γ (imp (sub 110 91) (mem 110 60)) := p.second.inst 110 (by decide)
  have t : Seq (mem 110 91::Γ) (sub 110 91) :=
    Alpha.convert (a.weak.mp Seq.top) (by decide)
  have v := Seq.gen 110 (s.weak.mp t).intro (fresh (by decide))
  have u : Seq Γ (imp (mem 27 90) (mem 27 91)) := r.second.first.inst 27 (by decide)
  have b := (v.inst 27 (by decide)).mp (u.mp r.second.second.second.first)
  have c : Seq Γ (imp (sub 90 91) (mem 90 60)) := p.second.inst 90 (by decide)
  exact (Seq.pair v (Seq.pair b (c.mp (Alpha.convert r.second.first (by decide))))).intro.intro.proof

private def square : Rule topPowers (imp level (ex 62 (conj (mem 62 84) box))) := by
  let Γ := [level,topPowers]
  have s : Seq Γ level := Seq.top
  have p : Seq Γ topPowers := Seq.top.weak
  have b : Seq Γ (imp (mem 61 84) (ex 62 (conj (mem 62 84) (RankPower.cover 61 62)))) :=
    Alpha.convert (p.inst 61 (by decide)) (by decide)
  have t : Seq Γ (imp SegmentRange.covers box) :=
    (Seq.mp.liftTree (Tree.generalize Stage.carrier ColumnSpace.cells)).inst 60 (by decide)
  have k : Seq Γ (ex 62 (conj (mem 62 84) box)) := by
    apply Seq.obtainEx (p.spec.mp s.first) _ (fresh (by decide)) (by decide)
    let q := conj (mem 61 84) (RankPower.cover 60 61)
    have a : Seq (q::Γ) q := Seq.top
    apply Seq.obtainEx (b.weak.mp a.first) _ (fresh (by decide)) (by decide)
    let u := conj (mem 62 84) (RankPower.cover 61 62)
    have f : Seq (u::q::Γ) u := Seq.top
    exact Seq.witness 62 (Seq.pair f.first (t.weak.weak.mp (Seq.pair a.second.weak f.second)))
  exact k.intro.intro.proof

def bound : Rule frameData (ex 60 (ex 62 envelope)) := by
  have s : Seq [frameData] frameData := Seq.top
  have a : Seq [frameData] (imp (mem 91 84) (ex 60 level)) :=
    Alpha.convert (s.first.inst 91 (by decide)) (by decide)
  have k : Seq [frameData] (ex 60 (ex 62 envelope)) := by
    apply Seq.obtainEx (a.mp s.second.second.second.second.second.second) _ (fresh (by decide)) (by decide)
    have h : Seq [level,frameData] level := Seq.top
    have b := ((Seq.mp.liftTree square).mp s.first.weak).mp h
    have i := ((Seq.mp.liftTree embed).mp s.weak).mp h
    apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
    have p : Seq [conj (mem 62 84) box,level,frameData] (conj (mem 62 84) box) := Seq.top
    exact Seq.witness 60 (Seq.witness 62 (Seq.pair p.first (Seq.pair p.second i.weak)))
  exact k.intro.proof

#print axioms facts
#print axioms bound
end LTF.C.Hilbert.C2.Geometry.Extension
