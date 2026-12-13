import LTF.UG2.LowMembers

/- G14. Adapted from integration/UG3 at 50af195, LTF/UG3/LiftSample.lean. -/
/-! Recover the elementary right map from the column, before reflection.
    The segment of that column describes any graph agreeing on V_d,
    including a graph with the smaller domain exactly V_d. -/
namespace LTF.UG2.LowProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Relation (fresh)
open Height (D describes cell inSquare memberOfValue)
open Descent (edge)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
open Small (agreesAt level)

def condition := conj (layer 116 117) (conj (OpenB.read (LTF.B.EmbeddingFormula.limit (116 : Fin 140)))
  (piece 41 117 118))
private def containedIn (x y : Nat) := all 15 (imp (mem 15 x) (mem 15 y))

private def restrictTrace : Rule (containedIn 117 D) (imp (piece 41 117 118)
    (imp (describes D 41 111) (describes 117 118 111))) := by
  let Γ := [inSquare 117,describes D 41 111,piece 41 117 118,containedIn 117 D]
  have t : Seq Γ (containedIn 117 D) := Seq.top.weak.weak.weak
  have p : Seq Γ (piece 41 117 118) := Seq.top.weak.weak
  have s : Seq Γ (describes D 41 111) := Seq.top.weak
  have x : Seq Γ (inSquare 117) := Seq.top
  have d : Seq Γ (imp (mem 16 117) (mem 16 D)) := t.inst 16 (by decide)
  have b := Seq.pair (t.spec.mp x.first) (d.mp x.second)
  have y := p.second.spec.spec.mp b
  have z := s.spec.spec.mp b
  have a : Seq Γ (iff (cell 118) (memberOfValue 111)) :=
    Seq.pair (Seq.intro (z.first.weak.mp (y.first.weak.mp Seq.top).second))
      (Seq.intro (y.second.weak.mp (Seq.pair x.weak (z.second.weak.mp Seq.top))))
  have r := Seq.gen 15 (Seq.gen 16 a.intro (fresh (by decide))) (fresh (by decide))
  exact r.intro.intro.intro.proof

private def compare : Rule (agreesAt 117 111 108)
    (imp (describes 117 118 111) (describes 117 118 108)) := by
  let Γ := [inSquare 117,describes 117 118 111,agreesAt 117 111 108]
  have h : Seq Γ (agreesAt 117 111 108) := Seq.top.weak.weak
  have d : Seq Γ (describes 117 118 111) := Seq.top.weak
  have q : Seq Γ (inSquare 117) := Seq.top
  have t : Seq Γ (imp (mem 15 117)
      (all 105 (iff (edge 111 15 105) (edge 108 15 105)))) := h.inst 15 (by decide)
  have s : Seq Γ (iff (edge 111 15 18) (edge 108 15 18)) :=
    (t.mp q.first).inst 18 (by decide)
  have a := d.spec.spec.mp q
  have l : Seq Γ (imp (cell 118) (memberOfValue 108)) := by
    apply Seq.intro
    apply Seq.obtainEx (a.first.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    let p := conj (edge 111 15 18) (mem 16 18)
    have w : Seq (p::cell 118::Γ) p := Seq.top
    exact Seq.witness 18 (Seq.pair (s.first.weak.weak.mp w.first) w.second)
  have r : Seq Γ (imp (memberOfValue 108) (cell 118)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let p := conj (edge 108 15 18) (mem 16 18)
    have w : Seq (p::memberOfValue 108::Γ) p := Seq.top
    exact a.second.weak.weak.mp (Seq.witness 18 (Seq.pair (s.second.weak.weak.mp w.first) w.second))
  have y := Seq.gen 16 (Seq.pair l r).intro (fresh (by decide))
  exact (Seq.gen 15 y (fresh (by decide))).intro.intro.proof

def describe : Rule (agreesAt 117 108 119) (imp (describes 117 118 108)
    (describes 117 118 119)) := by
  have t : Seq [] (imp (agreesAt 117 108 119)
      (imp (describes 117 118 108) (describes 117 118 119))) :=
    ((Seq.mp.liftTree (.generalize 108 (.generalize 111 compare))).inst 119
      (by decide)).inst 108 (by decide)
  exact t.proof

private def narrowAgreement : Rule (containedIn 117 D)
    (imp (agrees 111 108) (agreesAt 117 111 108)) := by
  let Γ := [mem 104 117,agrees 111 108,containedIn 117 D]
  have h : Seq Γ (containedIn 117 D) := Seq.top.weak.weak
  have a : Seq Γ (agrees 111 108) := Seq.top.weak
  have b : Seq Γ (imp (mem 104 117) (mem 104 D)) := h.inst 104 (by decide)
  have c := a.spec.mp (b.mp Seq.top)
  exact (Seq.gen 104 c.intro (fresh (by decide))).intro.intro.proof

def view := conj (valid 108 106) (describes 117 118 108)
def representatives := Height.block [106,107,108] view
private def resident := conj (valid 108 106) (conj (agrees 111 108)
  (conj (edge 111 27 106) (all 109 (imp (edge 111 27 109) (eq 109 106)))))
private def context := conj (containedIn 117 D) (piece 41 117 118)

private def recover : Rule context (imp (describes D 41 111)
    (imp (eligible 111) representatives)) := by
  let Γ := [resident,describes D 41 111,context]
  have c : Seq Γ context := Seq.top.weak.weak
  have h : Seq Γ resident := Seq.top
  have d := (((Seq.mp.liftTree restrictTrace).mp c.first).mp c.second).mp Seq.top.weak
  have a := ((Seq.mp.liftTree narrowAgreement).mp c.first).mp h.second.first
  have k := ((Seq.mp.liftTree compare).mp a).mp d
  have w : Seq Γ representatives :=
    Seq.witness 106 (Seq.witness 107 (Seq.witness 108 (Seq.pair h.first k)))
  exact (Height.unpack [106,107,108] w (by decide +kernel)).intro.intro.intro.proof

private def fromPool : Rule (conj poolLaw traces)
    (imp (Stage.elt 41) (imp context representatives)) := by
  let p := conj poolLaw traces
  let Γ := [context,Stage.elt 41,p]
  have h : Seq Γ p := Seq.top.weak.weak
  have d : Seq Γ context := Seq.top
  let u := conj (mem 111 Height.pool) (describes D 41 111)
  have t : Seq Γ (iff (Stage.elt 41) (conj (Height.clean 41) (ex 111 u))) :=
    h.second.inst 41 (by decide)
  have a : Seq Γ (iff (mem 111 Height.pool) (conj (mem 111 84) (eligible 111))) :=
    h.first.inst 111 (by decide +kernel)
  have r : Seq Γ representatives := by
    apply Seq.obtainEx (t.first.mp Seq.top.weak).second _ (fresh (by decide +kernel)) (by decide +kernel)
    have b : Seq (u::Γ) u := Seq.top
    exact (((Seq.mp.liftTree recover).mp d.weak).mp b.second).mp (a.first.weak.mp b.first).second
  exact r.intro.intro.intro.proof

private def sub : Rule layered (imp (layer 116 117) (containedIn 117 D)) := by
  let Γ := [layer 116 117,layered]
  have h : Seq Γ layered := Seq.top.weak
  have t : Seq Γ (imp Square.rankData (Endpoint.trans D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst D (by decide)
  have x : Seq Γ (imp (layer 116 117) (conj (mem 117 D) (Endpoint.trans 117))) :=
    (((Seq.mp.liftTree Square.layerFacts).mp h).inst 116 (by decide)).inst 117 (by decide)
  have s : Seq Γ (imp (mem 117 D) (all 41 (imp (mem 41 117) (mem 41 D)))) :=
    (t.mp ((Seq.mp.liftTree Square.fromLayered).mp h)).inst 117 (by decide)
  have d : Seq Γ (containedIn 117 D) := Alpha.convert (s.mp (x.mp Seq.top).first) (by decide)
  exact d.intro.intro.proof

def source : Rule carrierData (imp (Stage.elt 41) (imp condition representatives)) := by
  let Γ := [condition,Stage.elt 41,carrierData]
  have b : Seq Γ condition := Seq.top
  have c : Seq Γ carrierData := Seq.top.weak.weak
  have u := ((Seq.mp.liftTree sub).mp c.first.first.first.first).mp b.first
  have a := (Seq.mp.liftTree fromPool).mp (Seq.pair c.first.second c.second.first)
  exact ((a.mp Seq.top.weak).mp (Seq.pair u b.second.second)).intro.intro.intro.proof

end LTF.UG2.LowProof