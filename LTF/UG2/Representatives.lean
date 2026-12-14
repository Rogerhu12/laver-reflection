import LTF.UG2.RankGrowth
import LTF.UG2.RegularMap

/-! Work on the actual restricted graph in each eligibility witness.
The original pool member may have additional graph entries. No transfer
is applied to that larger graph. -/
namespace LTF.UG2.Representatives
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D tests inSquare describes memberOfValue)
open Descent (edge I)
open Relation (fresh)
open Stage (elt mul)

set_option maxRecDepth 8192

def transfers := conj Agreement.transport
  (conj CommonSquare.elementaryAt RankGrowth.transport)
abbrev Transfer := Rule (conj layered (valid 73 106)) transfers

private def restricted : Rule (conj (agrees 111 108) (describes D 41 111))
    (describes D 41 108) := by
  let p := conj (agrees 111 108) (describes D 41 111)
  let Γ := [inSquare D,p]
  have h : Seq Γ p := Seq.top.weak
  have a : Seq Γ (imp (mem 15 D)
      (all 105 (iff (edge 111 15 105) (edge 108 15 105)))) :=
    h.first.inst 15 (by decide +kernel)
  have b : Seq Γ (iff (edge 111 15 18) (edge 108 15 18)) :=
    (a.mp Seq.top.first).inst 18 (by decide +kernel)
  have d : Seq Γ (iff (memberOfValue 111) (memberOfValue 108)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
      exact Seq.witness 18 (Seq.pair (b.first.weak.weak.mp Seq.top.first) Seq.top.second)
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
      exact Seq.witness 18 (Seq.pair (b.second.weak.weak.mp Seq.top.first) Seq.top.second)
  have e := TransferCell.chain (h.second.spec.spec.mp Seq.top) d
  exact (Seq.gen 15 (Seq.gen 16 e.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def facts := conj layered (conj (valid 73 106) TransferImage.description)
private def useMap (t : Transfer) : Rule facts FiveValues.info := by
  have h : Seq [facts] facts := Seq.top
  have v := h.second.first
  have k := (Seq.mp.liftTree t).mp (Seq.pair h.first v)
  have f := (Seq.mp.liftTree RegularMap.total).mp v
  have r := (Seq.mp.liftTree RegularMap.members).mp v
  have s := (Seq.mp.liftTree RankGrowth.derive).mp
    (Seq.pair h.first (Seq.pair f k.second.second))
  have a : Seq [facts] Agreement.mapData :=
    Seq.pair f (Seq.pair (Seq.pair k.first h.second.second) s)
  exact (Seq.pair a (Seq.pair r k.second.first)).intro.proof

private def rep := conj (mem 111 Height.pool) (describes D 41 111)
private def datum := conj (valid 108 106) (conj (agrees 111 108)
  (conj (edge 111 27 106) (all 109 (imp (edge 111 27 109) (eq 109 106)))))
private def source := conj layered (conj poolLaw traces)
private def state := [datum,rep,elt 41,source]

private def choose (t : Transfer) : Seq state (ex 73 FiveValues.info) := by
  have a : Seq state datum := Seq.top
  have b : Seq state rep := Seq.top.weak
  have h : Seq state source := Seq.top.weak.weak.weak
  have d := (Seq.mp.liftTree restricted).mp (Seq.pair a.second.first b.second)
  have f : Seq state (imp (conj layered (conj (valid 108 106) (describes D 41 108)))
      (FiveValues.info.change 73 108)) :=
    (Seq.mp.liftTree (.generalize 73 (useMap t))).inst 108 (by decide +kernel)
  have y := f.mp (Seq.pair h.first (Seq.pair a.first d))
  let p := all 73 (neg FiveValues.info)
  have z : Seq (p::state) p := Seq.top
  exact Seq.deny y.weak (z.inst 108 (by decide +kernel))

private def supply (t : Transfer) : Rule source FiveValues.supply := by
  let Γ := [elt 41,source]
  have h : Seq Γ source := Seq.top.weak
  have u : Seq Γ (iff (elt 41) (conj (Height.clean 41) (ex 111 rep))) :=
    h.second.second.inst 41 (by decide +kernel)
  have k := (u.first.mp Seq.top).second
  have d : Seq Γ (ex 73 FiveValues.info) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    have r : Seq (rep::Γ) (iff (mem 111 Height.pool)
        (conj (mem 111 84) (eligible 111))) := h.second.first.weak.inst 111 (by decide +kernel)
    have f := (r.first.mp Seq.top.first).second
    exact (Height.unpack [106,107,108] (choose t) (by decide +kernel)).intro.mp f
  exact (Seq.gen 41 d.intro (fresh (by decide +kernel))).intro.proof

def geometric (t : Transfer) : Rule carrierData Geometric.input := by
  have h : Seq [carrierData] carrierData := Seq.top
  have a : Seq [carrierData] layered := h.first.first.first.first
  have d := (Seq.mp.liftTree (supply t)).mp
    (Seq.pair a (Seq.pair h.first.second h.second.first))
  exact ((Seq.mp.liftTree FiveValues.enough).mp (Seq.pair a d)).intro.proof

def readings (t : Rule ready Stage.total)
    (l : Rule ready (all 41 (imp (elt 41) (mul I 41 41))))
    (e : Transfer) : Rule ready Distribution.readings := by
  have h : Seq [ready] ready := Seq.top
  have d := (Seq.mp.liftTree (geometric e)).mp h.first.first
  exact Geometric.finish t l d.intro.proof

end LTF.UG2.Representatives
