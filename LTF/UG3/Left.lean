import LTF.UG3.Basic
import LTF.UG3.Rows
import LTF.UG3.Values
import LTF.UG3.Prefix

namespace LTF.UG3
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Stage (elt g)
open Descent (R X edge)
open Right (L U P)
open Orbit (Q)

namespace Iterate

private def baseData := conj inputs Orbit.bounded

private def setup (generator : Rule carrierData (elt g)) (total : Rule ready Stage.total) :
    Rule selected baseData := by
  have h : Seq [selected] selected := Seq.top
  have c := (Seq.mp.liftTree ticketCarrier).mp h.first
  have a := (Seq.mp.liftTree generator).mp c
  have b := (Seq.mp.liftTree total).mp h.first.first
  exact (Seq.pair (Seq.pair a b) ((Seq.mp.liftTree boundedAt).mp c)).intro.proof

private def column : Rule (conj baseData (Stage.column g)) (ex Q (complete R Q)) := by
  let p := conj baseData (Stage.column g)
  have h : Seq [p] p := Seq.top
  have f := (Seq.mp.liftTree columnFunction).mp (Seq.pair h.first.first h.second)
  have d := Seq.pair h.first.second (Seq.pair h.first.first.first f)
  exact ((Seq.mp.liftTree alongColumn).mp d).intro.proof

def makeLeft (generator : Rule carrierData (elt g)) (total : Rule ready Stage.total) :
    Rule selected (Height.block [L,Q,X] leftGraphs) := by
  have h : Seq [selected] selected := Seq.top
  have b := (Seq.mp.liftTree (setup generator total)).mp h
  have l := (Seq.mp.liftTree rowExists).mp b.first
  have q := (Seq.mp.liftTree column).mp (Seq.pair b h.second.first)
  have result : Seq [selected] (Height.block [L,Q,X] leftGraphs) := by
    apply Seq.obtainEx l _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx q.weak _ (fresh (by decide)) (by decide)
    have d : Seq [complete R Q,fullRow,selected] (complete R Q) := Seq.top
    have t := (Seq.mp.liftTree rangeExists).mp d.first.second.second.second
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    let Γ := [Orbit.values,complete R Q,fullRow,selected]
    have v : Seq Γ Orbit.values := Seq.top
    have m : Seq Γ fullRow := Seq.top.weak.weak
    have o := Seq.pair d.second.first.weak (Seq.pair v d.second.second.weak)
    have y : Seq Γ leftGraphs := Seq.pair h.weak.weak.weak
      (Seq.pair m (Seq.pair d.first.first.weak o))
    exact Seq.witness L (Seq.witness Q (Seq.witness X y))
  exact result.intro.proof

private def atLast : Rule (conj Statement.inductiveAtZero (complete L P)) prefixP := by
  let p := conj Statement.inductiveAtZero (complete L P)
  have h : Seq [p] p := Seq.top
  have u := h.second.second.first.spec.first.mp h.first
  have v : Seq [p] (ex 15 (edge P 0 15)) := by
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    apply Seq.deny (Seq.top (p := edge P 0 3)).weak
    exact (Seq.top (p := all 15 (neg (edge P 0 15)))).inst 3 (by decide)
  exact (Seq.pair h.second.first.first (Seq.pair h.second.first.second.second.first v)).intro.proof

private def alongL : Rule (conj baseData fullRow) (ex P (complete L P)) := by
  let p := conj baseData fullRow
  have h : Seq [p] p := Seq.top
  have f := (Seq.mp.liftTree rowFunction).mp (Seq.pair h.first.first h.second)
  have d := Seq.pair h.first.second (Seq.pair h.first.first.first f)
  exact ((Seq.mp.liftTree alongRow).mp d).intro.proof

private def index : Rule carrierData Statement.inductiveAtZero := by
  have h : Seq [carrierData] carrierData := Seq.top
  have d : Seq [carrierData] layered := h.first.first.first.first
  exact d.first.first.first.intro.proof

def makeRight (generator : Rule carrierData (elt g)) (total : Rule ready Stage.total) :
    Rule leftGraphs (Height.block [U,P] powers) := by
  have h : Seq [leftGraphs] leftGraphs := Seq.top
  have b := (Seq.mp.liftTree (setup generator total)).mp h.first
  have p := (Seq.mp.liftTree alongL).mp (Seq.pair b h.second.first)
  have i := (Seq.mp.liftTree (cut graphCarrier index)).mp h
  have result : Seq [leftGraphs] (Height.block [U,P] powers) := by
    apply Seq.obtainEx (Seq.mp.liftTree Prefix.graph) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx p.weak _ (fresh (by decide)) (by decide)
    let Γ := [complete L P,prefixU,leftGraphs]
    have u : Seq Γ prefixU := Seq.top.weak
    have d : Seq Γ (complete L P) := Seq.top
    have v := (Seq.mp.liftTree atLast).mp (Seq.pair i.weak.weak d)
    have z : Seq Γ powers := Seq.pair h.weak.weak (Seq.pair u v)
    exact Seq.witness U (Seq.witness P z)
  exact result.intro.proof

end Iterate

/-- G27. Exact row of the same table, iteration of its selected column,
    and the separated range. -/
def left (generator : Rule carrierData (elt g)) (total : Rule ready Stage.total) :
    Rule selected (Height.block [L,Q,X] leftGraphs) :=
  Iterate.makeLeft generator total

/-- G32. Restrict the original chain through k. The left row has a total
    iterate, from which only the required predecessor law and last entry
    are exported. -/
def right (generator : Rule carrierData (elt g)) (total : Rule ready Stage.total) :
    Rule leftGraphs (Height.block [U,P] powers) :=
  Iterate.makeRight generator total

end LTF.UG3
