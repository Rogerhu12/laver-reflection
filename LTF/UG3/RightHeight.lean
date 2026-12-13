import LTF.UG3.Short
import LTF.UG3.OrdinalImages

/-! The height used for the right-hand graph is an actual image of
the ordinal d. The placement of this height in V_eta includes the
case where the comparison target has height exactly eta. -/
namespace LTF.UG3.Small
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open RankRule (H)
open Descent (edge)
open Height (D small)
open EntryCanon (query)
open Narrow (fresh)
set_option maxRecDepth 8192

private def modelHeight := conj (RankHeight.frame 106)
  (conj (LimitPair.down.change 30 106) ((OpenB.domainStage.change 1 106).change 3 107))

private def heights : Rule (valid 108 106) modelHeight := by
  let v := valid 108 106
  have h : Seq [v] v := Seq.top
  have o := h.second.first.first
  have a : Seq [v] (Endpoint.trans 106) := Alpha.convert o.first (by decide)
  have b : Seq [v] (RankHeight.linear 106) := Alpha.convert o.second.second (by decide)
  have c : Seq [v] (LimitPair.down.change 30 106) := Alpha.convert o.second.first (by decide)
  let p := OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107)
  let t := (OpenB.domainStage.change 1 106).change 3 107
  have d : Seq [v] t :=
    (Seq.mp.liftTree (Alpha.sound 96 p t (by decide))).mp h.second.second.first
  exact (Seq.pair (Seq.pair a b) (Seq.pair c d)).intro.proof

private def indexTest : Rule modelHeight (RankHeight.test 106 107) := by
  have h : Seq [modelHeight] modelHeight := Seq.top
  let p := ((Nested.graph H).change 1 106).change 3 107
  have g : Seq [modelHeight] (imp ((OpenB.domainStage.change 1 106).change 3 107) (ex H p)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 Nested.hierarchy))).inst 106
      (by decide)).inst 107 (by decide)
  have r : Seq [modelHeight] (RankHeight.test 106 107) := by
    apply Seq.obtainEx (g.mp h.second.second) _ (fresh (by decide)) (by decide)
    let Γ := [p,modelHeight]
    have k : Seq Γ p := Seq.top
    have u : Seq Γ (imp (conj (RankHeight.frame 106)
        (conj (LimitPair.down.change 30 106) RankBridge.raw)) (RankHeight.good 106)) :=
      (Seq.mp.liftTree (.generalize 30 RankHeight.derive)).inst 106 (by decide)
    have w := u.mp (Seq.pair h.first.weak (Seq.pair h.second.first.weak k.first))
    have t : Seq Γ (imp (query H 106 107) (RankHeight.test 106 107)) :=
      w.inst 107 (by decide)
    exact t.mp k.second.first
  exact r.intro.proof

private def eta := conj (Endpoint.trans 90) (all 34 (imp (mem 34 90) (mem 34 91)))
private def large : Rule layered eta := by
  have h : Seq [layered] layered := Seq.top
  let p := conj (OpenB.read (B.EmbeddingFormula.limit (90 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (90 : Fin 100) 91))
  let t := ((conj OpenB.low OpenB.domainStage).change 1 90).change 3 91
  have b : Seq [layered] p := Seq.pair h.second.first.second.second h.second.second.second.first
  have c : Seq [layered] t := (Seq.mp.liftTree (Alpha.sound 96 p t (by decide))).mp b
  have a : Seq [layered] (imp t (all 34 (imp (mem 34 90) (mem 34 91)))) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize D Interpolation.onLevel))).inst 90
      (by decide)).inst 91 (by decide)
  have d : Seq [layered] (Endpoint.trans 90) := Alpha.convert b.first.first.first (by decide)
  exact (Seq.pair d (a.mp c)).intro.proof

private def atMost : Rule eta (imp (Narrow.le 106 90) (imp (mem small 106) (mem small 91))) := by
  let Γ := [mem small 106,Narrow.le 106 90,eta]
  have t : Seq Γ eta := Seq.top.weak.weak
  have a : Seq Γ (Narrow.le 106 90) := Seq.top.weak
  have x : Seq Γ (mem small 106) := Seq.top
  have u : Seq Γ (imp (mem 106 90) (all 41 (imp (mem 41 106) (mem 41 90)))) :=
    t.first.inst 106 (by decide)
  have b : Seq Γ (mem small 90) := by
    let n := neg (mem small 90)
    have e : Seq (n::Γ) (neg (mem 106 90)) := by
      have d : Seq (mem 106 90::n::Γ) (imp (mem small 106) (mem small 90)) :=
        (u.weak.weak.mp Seq.top).inst small (by decide)
      exact Seq.deny (d.mp x.weak.weak) Seq.top.weak
    exact Seq.raa (eqMove (a.weak.mp e) x.weak rfl) Seq.top
  have k : Seq Γ (imp (mem small 90) (mem small 91)) := t.second.inst small (by decide)
  exact (k.mp b).intro.intro.intro.proof

private def placed : Rule layered (imp (valid 108 106) (imp (mem small 107)
    (imp (RankHeight.ordinal small) (mem small 91)))) := by
  let Γ := [RankHeight.ordinal small,mem small 107,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak
  have r : Seq Γ (imp (mem small 107) (imp (RankHeight.ordinal small) (mem small 106))) :=
    ((Seq.mp.liftTree (LTF.U1.cut heights indexTest)).mp v).inst small (by decide)
  have y := ((Seq.mp.liftTree atMost).mp ((Seq.mp.liftTree large).mp h)).mp v.first
  exact (y.mp ((r.mp Seq.top.weak).mp Seq.top)).intro.intro.intro.intro.proof

private def upperImage := conj (query 108 116 small) (mem small 107)
private def chooseValue : Rule (valid 108 106) (imp (mem 116 D) (ex small upperImage)) := by
  let Γ := [mem 116 D,valid 108 106]
  have h : Seq Γ (valid 108 106) := Seq.top.weak
  have t : Seq Γ (Coordinate.total 108 D) :=
    Alpha.convert h.second.second.second.first.first.first.second (by decide)
  have a : Seq Γ (imp (mem 116 D) (ex 37 ((LevelQuery.unique 108).change 36 116))) :=
    t.inst 116 (by decide)
  have b : Seq Γ (all 116 (all small (imp (query 108 116 small) (mem small 107)))) :=
    Alpha.convert h.second.second.second.first.first.second (by decide)
  have r : Seq Γ (ex small upperImage) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    let p := (LevelQuery.unique 108).change 36 116
    have v : Seq (p::Γ) p := Seq.top
    exact Seq.witness small (Seq.pair v.first (b.spec.spec.weak.mp v.first))
  exact r.intro.intro.proof

private def transmits : Rule (conj layered (valid 108 106)) (Three.sends 108) := by
  have h : Seq [] (all 1 (imp (conj layered (valid 108 1)) (Three.sends 108))) :=
    ⟨.generalize 1 Interpolation.transmits⟩
  exact (h.inst 106 (by decide +kernel)).proof

private def value := conj (edge 108 116 small) (conj (mem small 91) (RankHeight.ordinal small))

private def readValue : Rule layered (imp (valid 108 106) (imp (mem 116 27)
    (imp upperImage value))) := by
  let Γ := [upperImage,mem 116 27,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak
  have g : Seq Γ upperImage := Seq.top
  have a := (Seq.mp.liftTree transmits).mp (Seq.pair h v)
  have b : Seq Γ (imp (mem 116 27) (RankHeight.ordinal 116)) :=
    ((Seq.mp.liftTree Interpolation.belowGamma).mp h).inst 116 (by decide)
  have z : Seq Γ (imp (query 108 116 small)
      (imp (RankHeight.ordinal 116) (RankHeight.ordinal small))) :=
    (a.inst 116 (by decide)).inst small (by decide)
  have o := (z.mp g.first).mp (b.mp Seq.top.weak)
  have y := ((((Seq.mp.liftTree placed).mp h).mp v).mp g.second).mp o
  have e : Seq Γ (iff (query 108 116 small) (edge 108 116 small)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 116 (by decide)).inst small (by decide)
  exact (Seq.pair (e.first.mp g.first) (Seq.pair y o)).intro.intro.intro.intro.proof

def boundExists : Rule layered (imp (valid 108 106) (imp (layer 116 117)
    (ex small (conj (edge 108 116 small) (conj (mem small 91) (RankHeight.ordinal small)))))) := by
  let Γ := [layer 116 117,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak
  have l : Seq Γ (layer 116 117) := Seq.top
  have a : Seq Γ (imp (mem 116 27) (mem 116 D)) :=
    ((Seq.mp.liftTree Interpolation.below).mp h).inst 116 (by decide)
  have t := ((Seq.mp.liftTree chooseValue).mp v).mp (a.mp l.first)
  have b := (((Seq.mp.liftTree readValue).mp h).mp v).mp l.first
  have u : Seq Γ (ex small value) := by
    apply Seq.obtainEx t _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness small (b.weak.mp Seq.top)
  exact u.intro.intro.intro.proof

def targetIndices : Rule (valid 108 106)
    (conj (RankHeight.frame 106) (RankHeight.test 106 107)) := by
  have h : Seq [valid 108 106] modelHeight := ⟨heights⟩
  exact (Seq.pair h.first ((Seq.mp.liftTree indexTest).mp h)).intro.proof

def imageOrdinal : Rule layered (imp (valid 108 106) (imp (mem 61 27)
    (imp (edge 108 61 70) (RankHeight.ordinal 70)))) := by
  let Γ := [edge 108 61 70,mem 61 27,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak
  have a := (Seq.mp.liftTree transmits).mp (Seq.pair h v)
  have b : Seq Γ (imp (mem 61 27) (RankHeight.ordinal 61)) :=
    ((Seq.mp.liftTree Interpolation.belowGamma).mp h).inst 61 (by decide)
  have w : Seq Γ (all 31 (all 32 (imp (query 108 31 32)
      (imp (RankHeight.ordinal 31) (RankHeight.ordinal 32))))) :=
    Alpha.convert a (by decide)
  have z : Seq Γ (imp (query 108 61 70)
      (imp (RankHeight.ordinal 61) (RankHeight.ordinal 70))) :=
    (w.inst 61 (by decide)).inst 70 (by decide)
  have e : Seq Γ (iff (query 108 61 70) (edge 108 61 70)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 61 (by decide)).inst 70 (by decide)
  exact ((z.mp (e.second.mp Seq.top)).mp (b.mp Seq.top.weak)).intro.intro.intro.intro.proof

end LTF.UG3.Small
