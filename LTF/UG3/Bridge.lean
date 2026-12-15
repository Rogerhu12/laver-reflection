import LTF.UG3.Compare

/-! Apply the three-parameter rank tests to the comparison map in
a pool witness, and use agreement to return to the representative. -/
namespace LTF.UG3.Relative
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (D F pool)
open Descent (edge)
open EntryCanon (query)
open RankRule (sub)
open MapCells (renamed)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def moveJ : Rule (OpenB.elementary.change 5 108) (compareAt 108 3 4) := by
  have d : Seq [] (all 5 (imp OpenB.elementary (compareAt 5 3 4))) :=
    ⟨.generalize 5 compareModels⟩
  exact (d.inst 108 (by decide +kernel)).proof

private def moveV : Rule ((OpenB.elementary.change 5 108).change 4 107)
    (compareAt 108 3 107) := by
  have d : Seq [] (all 4 (imp (OpenB.elementary.change 5 108)
      (compareAt 108 3 4))) := ⟨.generalize 4 moveJ⟩
  exact (d.inst 107 (by decide +kernel)).proof

private def moveD : Rule renamed (compareAt 108 D 107) := by
  have d : Seq [] (all 3 (imp ((OpenB.elementary.change 5 108).change 4 107)
      (compareAt 108 3 107))) := ⟨.generalize 3 moveV⟩
  exact (d.inst D (by decide +kernel)).proof

def sourceModel : Rule layered (model D) := by
  have a : Seq [layered] (imp Square.rankData (model D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 rankModel))).inst 27
      (by decide)).inst D (by decide)
  exact (a.mp ((Seq.mp.liftTree Square.fromLayered).mp Seq.top)).intro.proof

def targetModel : Rule (valid 108 106) (model 107) := by
  let p := valid 108 106
  let src := conj (OpenB.read (B.EmbeddingFormula.limit (106 : Fin 120)))
    (OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107))
  let dst := ((conj OpenB.low OpenB.domainStage).change 1 106).change 3 107
  have h : Seq [p] p := Seq.top
  have t : Seq [p] src := Seq.pair h.second.first h.second.second.first
  have a : Seq [p] (imp dst (model 107)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 rankModel))).inst 106
      (by decide)).inst 107 (by decide)
  exact (a.mp ((Seq.mp.liftTree (Alpha.sound 80 src dst (by decide +kernel))).mp t)).intro.proof

def onGraph : Rule (agrees F 108) (all 60 (all 61 (imp (mem 60 D)
    (imp (edge F 60 61) (query 108 60 61))))) := by
  let Γ := [edge F 60 61,mem 60 D,agrees F 108]
  have h : Seq Γ (agrees F 108) := Seq.top.weak.weak
  have w : Seq Γ (imp (mem 60 D) (all 105 (iff (edge F 60 105) (edge 108 60 105)))) :=
    h.inst 60 (by decide)
  have y : Seq Γ (iff (edge F 60 61) (edge 108 60 61)) :=
    (w.mp Seq.top.weak).inst 61 (by decide)
  have v : Seq Γ (iff (query 108 60 61) (edge 108 60 61)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 60 (by decide)).inst 61 (by decide)
  have t := v.second.mp (y.first.mp Seq.top)
  exact (Seq.gen 60 (Seq.gen 61 t.intro.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def graphs (s t v x y z : Nat) :=
  conj (edge F s x) (conj (edge F t y) (edge F v z))
private def allTests := all 64 (all 65 (all 66 (all 67 (all 68 (all 69
  (imp (points D 64 65 66) (imp (graphs 64 65 66 67 68 69)
    (consequences 64 65 66 67 68 69))))))))

private def reduced := conj (model D) (conj (valid 108 106) (agrees F 108))
private def onComparison : Rule reduced allTests := by
  let Γ := [graphs 64 65 66 67 68 69,points D 64 65 66,reduced]
  have h : Seq Γ reduced := Seq.top.weak.weak
  have p : Seq Γ (points D 64 65 66) := Seq.top.weak
  have e : Seq Γ (graphs 64 65 66 67 68 69) := Seq.top
  have a := (Seq.mp.liftTree targetModel).mp h.second.first
  have m := (Seq.mp.liftTree MapCells.lower).mp h.second.first.second.second.second.first
  have r := ((Seq.mp.liftTree moveD).mp m).mp (Seq.pair h.first a)
  have t : Seq Γ (imp (entries 108 64 65 66 67 68 69) (consequences 64 65 66 67 68 69)) :=
    (((((r.inst 64 (by decide)).inst 65 (by decide)).inst 66 (by decide)).inst 67
      (by decide)).inst 68 (by decide)).inst 69 (by decide)
  have f := (Seq.mp.liftTree onGraph).mp h.second.second
  have v64 : Seq Γ (imp (mem 64 D) (imp (edge F 64 67) (query 108 64 67))) :=
    (f.inst 64 (by decide)).inst 67 (by decide)
  have v65 : Seq Γ (imp (mem 65 D) (imp (edge F 65 68) (query 108 65 68))) :=
    (f.inst 65 (by decide)).inst 68 (by decide)
  have v66 : Seq Γ (imp (mem 66 D) (imp (edge F 66 69) (query 108 66 69))) :=
    (f.inst 66 (by decide)).inst 69 (by decide)
  have u := t.mp (Seq.pair ((v64.mp p.first).mp e.first) (Seq.pair
    ((v65.mp p.second.first).mp e.second.first) ((v66.mp p.second.second).mp e.second.second)))
  have y := Seq.gen 69 u.intro.intro (fresh (by decide +kernel))
  have b := Seq.gen 68 y (fresh (by decide +kernel))
  have c := Seq.gen 67 b (fresh (by decide +kernel))
  have d := Seq.gen 66 c (fresh (by decide +kernel))
  have z := Seq.gen 65 d (fresh (by decide +kernel))
  exact (Seq.gen 64 z (fresh (by decide +kernel))).intro.proof

private def fromPool : Rule (conj layered (conj poolLaw (mem F pool))) allTests := by
  let p := conj layered (conj poolLaw (mem F pool))
  let r := conj (valid 108 106) (conj (agrees F 108)
    (conj (edge F 27 106) (all 109 (imp (edge F 27 109) (eq 109 106)))))
  have h : Seq [p] p := Seq.top
  have b := (Seq.mp.liftTree sourceModel).mp h.first
  have t : Seq [p] (iff (mem F pool) (conj (mem F 84) (eligible F))) :=
    h.second.first.inst F (by decide)
  have a := (t.first.mp h.second.second).second
  have v : Seq [r,model D] r := Seq.top
  have w := (Seq.mp.liftTree onComparison).mp (Seq.pair (Seq.top (p := model D)).weak
    (Seq.pair v.first v.second.first))
  have x := Height.unpack [106,107,108] w (by decide)
  exact (((Seq.mp.liftTree x.intro.intro.proof).mp b).mp a).intro.proof

private def ternary : Rule allTests Rectangle.transport := by
  let Γ := [graphs 64 65 66 67 68 69,points D 64 65 66,allTests]
  have t : Seq Γ allTests := Seq.top.weak.weak
  have a := ((t.spec.spec.spec.spec.spec.spec.mp Seq.top.weak).mp Seq.top).first
  have u := Seq.gen 68 (Seq.gen 69 a.intro.intro (fresh (by decide))) (fresh (by decide))
  have v := Seq.gen 66 (Seq.gen 67 u (fresh (by decide))) (fresh (by decide))
  exact (Seq.gen 64 (Seq.gen 65 v (fresh (by decide))) (fresh (by decide))).intro.proof

private def binary := conj (mem 64 D) (mem 65 D)
private def edges := conj (edge F 64 66) (edge F 65 67)
private def binaryCtx := [edges,binary,allTests]
private def two : Seq binaryCtx (consequences 64 65 65 66 67 67) := by
  have t : Seq binaryCtx allTests := Seq.top.weak.weak
  have d : Seq binaryCtx binary := Seq.top.weak
  have e : Seq binaryCtx edges := Seq.top
  have a : Seq binaryCtx (imp (points D 64 65 65) (imp (graphs 64 65 65 66 67 67)
      (consequences 64 65 65 66 67 67))) :=
    (((t.spec.spec.inst 65 (by decide)).inst 66 (by decide)).inst 67 (by decide)).inst 67 (by decide)
  exact (a.mp (Seq.pair d.first (Seq.pair d.second d.second))).mp
    (Seq.pair e.first (Seq.pair e.second e.second))

private def powerTransfer : Rule allTests RankImage.transfer := by
  have u := Seq.gen 66 (Seq.gen 67 two.second.first.intro.intro (fresh (by decide)))
    (fresh (by decide))
  exact (Seq.gen 64 (Seq.gen 65 u (fresh (by decide))) (fresh (by decide))).intro.proof

def subsetTransfer : Rule (conj layered (conj poolLaw (mem F pool))) (all 64 (all 65 (all 66
    (all 67 (imp (conj (mem 64 D) (mem 65 D)) (imp (conj (edge F 64 66) (edge F 65 67))
      (iff (sub 64 65) (sub 66 67)))))))) := by
  have u := Seq.gen 66 (Seq.gen 67 two.second.second.intro.intro (fresh (by decide)))
    (fresh (by decide))
  have v := Seq.gen 64 (Seq.gen 65 u (fresh (by decide))) (fresh (by decide))
  exact LTF.U1.cut fromPool v.intro.proof

def transfers : Rule (conj layered (conj poolLaw (mem F pool))) Rectangle.transferData := by
  let p := conj layered (conj poolLaw (mem F pool))
  have h : Seq [p] p := Seq.top
  have t := (Seq.mp.liftTree fromPool).mp h
  exact (Seq.pair ((Seq.mp.liftTree ternary).mp t) ((Seq.mp.liftTree powerTransfer).mp t)).intro.proof

end LTF.UG3.Relative

namespace LTF.UG3
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry

/-- G26. The same choice of comparison map works on every column. -/
def agreeBefore : Rule C2.Geometry.Before.body Height.compatible := by
  have h : Seq [C2.Geometry.Before.body] C2.Geometry.Before.body := Seq.top
  have c : Seq [C2.Geometry.Before.body] carrierData := h.first.first
  have l : Seq [C2.Geometry.Before.body] layered := c.first.first.first.first
  have a := (Seq.mp.liftTree Relative.transfers).mp
    (Seq.pair l (Seq.pair c.first.second h.second.second.first.first))
  exact (((Seq.mp.liftTree Rectangle.afterTransfer).mp h).mp a).intro.proof

def agree : Rule interpolationBody Height.compatible :=
  C2.Geometry.Before.laterAgree agreeBefore

end LTF.UG3
