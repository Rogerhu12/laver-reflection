import LTF.UG3.RankMap
import LTF.UG3.Motion

/-! A fixed ordinal keeps its rank cutoff as an upper bound. The
history witnesses and the two image witnesses are eliminated before
quantifying over the hierarchy. -/
namespace LTF.UG3.Projection
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (D F pool)
open Descent (edge I)
open RankRule (H sub)
open EntryCanon (query)
set_option maxRecDepth 8192

private def poolFrame := conj layered (conj poolLaw (mem F pool))
private def available := conj (eligible F) (conj Square.onDomain (Endpoint.trans D))
private def prepare : Rule poolFrame available := by
  have h : Seq [poolFrame] poolFrame := Seq.top
  have t : Seq [poolFrame] (iff (mem F pool) (conj (mem F 84) (eligible F))) :=
    h.second.first.inst F (by decide)
  have e := (t.first.mp h.second.second).second
  have a := (Seq.mp.liftTree Square.totalF).mp h.second
  have b := ((Seq.mp.liftTree Relative.sourceModel).mp h.first).first
  exact (Seq.pair e (Seq.pair a b)).intro.proof

private def imageBound := conj (mem 62 D) (conj (edge F 62 75) (sub 75 62))

private def getBound : Rule available (imp Square.readyRank (imp original
    (imp (edge F 61 61) (imp History.graph (ex 75 imageBound))))) := by
  let Γ := [History.graph,edge F 61 61,original,Square.readyRank,available]
  have h : Seq Γ available := Seq.top.weak.weak.weak.weak
  have r : Seq Γ Square.readyRank := Seq.top.weak.weak.weak
  have o : Seq Γ original := Seq.top.weak.weak
  have e : Seq Γ (edge F 61 61) := Seq.top.weak
  have a : Seq Γ evaluated := (Seq.mp.liftTree source).mp (Seq.pair h.second.second Seq.top)
  have p : Seq Γ (imp (mem 66 D) (ex 123 (edge F 66 123))) := h.second.first.inst 66 (by decide)
  have q : Seq Γ (imp (mem 62 D) (ex 123 (edge F 62 123))) := h.second.first.inst 62 (by decide)
  have x : Seq Γ (ex 74 (edge F 66 74)) := Alpha.convert (p.mp a.first.first) (by decide)
  have y : Seq Γ (ex 75 (edge F 62 75)) := Alpha.convert (q.mp a.first.second.second) (by decide)
  have b := ((((Seq.mp.liftTree preservedBound).mp h.first).mp r).mp o).mp a
  have w : Seq Γ (ex 75 imageBound) := by
    apply Seq.obtainEx x _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide +kernel)) (by decide)
    let Δ := edge F 62 75::edge F 66 74::Γ
    have k : Seq Δ imageEntries := Seq.pair Seq.top.weak (Seq.pair e.weak.weak Seq.top)
    have u := b.weak.weak.mp k
    exact Seq.witness 75 (Seq.pair a.first.second.second.weak.weak (Seq.pair Seq.top u))
  exact w.intro.intro.intro.intro.intro.proof

private def localTest : Rule poolFrame (imp imageBound (Fix.localAt 62)) := by
  let Γ := [sub 60 62,edge F 60 63,mem 60 D,imageBound,poolFrame]
  have h : Seq Γ poolFrame := Seq.top.weak.weak.weak.weak
  have t : Seq Γ imageBound := Seq.top.weak.weak.weak
  have a : Seq Γ (imp (conj (mem 60 D) (mem 62 D))
      (imp (conj (edge F 60 63) (edge F 62 75)) (iff (sub 60 62) (sub 63 75)))) :=
    (((((Seq.mp.liftTree Relative.subsetTransfer).mp h).inst 60 (by decide)).inst 62
      (by decide)).inst 63 (by decide)).inst 75 (by decide)
  have b := (a.mp (Seq.pair Seq.top.weak.weak t.first)).mp (Seq.pair Seq.top.weak t.second.first)
  have d := b.first.mp Seq.top
  have v : Seq Γ (sub 63 62) :=
    Seq.gen 16 (Seq.intro (t.second.second.spec.weak.mp (d.spec.weak.mp Seq.top)))
      (fresh (by decide +kernel))
  have u := Seq.gen 63 v.intro.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 60 u (fresh (by decide +kernel))).intro.intro.proof

private def individual : Rule poolFrame (imp Square.readyRank (imp original
    (imp (edge F 61 61) (imp (ex 66 History.graph) (Fix.localAt 62))))) := by
  let Γ := [ex 66 History.graph,edge F 61 61,original,Square.readyRank,poolFrame]
  have h : Seq Γ poolFrame := Seq.top.weak.weak.weak.weak
  have z := (Seq.mp.liftTree prepare).mp h
  have a := ((((Seq.mp.liftTree getBound).mp z).mp Seq.top.weak.weak.weak).mp
    Seq.top.weak.weak).mp Seq.top.weak
  have v : Seq Γ (Fix.localAt 62) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx (a.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    exact ((Seq.mp.liftTree localTest).mp h.weak.weak).mp Seq.top
  exact v.intro.intro.intro.intro.intro.proof

private def atReady (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule (conj ready (mem F pool)) Fix.rankTransport := by
  let p := conj ready (mem F pool)
  let Γ := [edge F 61 61,query H 61 62,mem 61 27,Square.readyRank,p]
  have h : Seq Γ p := Seq.top.weak.weak.weak.weak
  have r : Seq Γ Square.readyRank := Seq.top.weak.weak.weak
  have c : Seq Γ carrierData := h.first.first.first
  have a : Seq Γ poolFrame :=
    Seq.pair c.first.first.first.first (Seq.pair c.first.second h.second)
  have o : Seq Γ original := Seq.pair Seq.top.weak.weak Seq.top.weak
  have w := ((((Seq.mp.liftTree (History.construct unit units)).mp h.first).mp r).mp
    o.first).mp o.second
  have b := ((((Seq.mp.liftTree individual).mp a).mp r).mp o).mp Seq.top
  have y := Seq.gen 62 (b.mp w).intro.intro.intro (fresh (by decide +kernel))
  have z := Seq.gen 61 y (fresh (by decide +kernel))
  exact (Seq.gen H z.intro (fresh (by decide +kernel))).intro.proof

def rankTransport (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule Interpolation.opened Fix.rankTransport := by
  have h : Seq [Interpolation.opened] Interpolation.opened := Seq.top
  have m : Seq [Interpolation.opened] (mem F pool) := h.second.second.first.second.first.first.first
  exact ((Seq.mp.liftTree (atReady unit units)).mp (Seq.pair h.first.first m)).intro.proof

end LTF.UG3.Projection
