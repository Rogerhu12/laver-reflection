import LTF.UG3.Empty
import LTF.UG3.Membership

/-! The comparison map witnesses the full elementary clause. Only
its graph on D is identified with the lifted representative K. -/
namespace LTF.UG3.MapCells
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (D K pool)
open Descent (edge)
open Big (fresh)
set_option maxRecDepth 8192

private def moveJ : Rule (OpenB.elementary.change 5 108)
    (Empty.transport 108 3 4) := by
  have d : Seq [] (all 5 (imp OpenB.elementary (Empty.transport 5 3 4))) :=
    ⟨.generalize 5 Empty.reflectEmpty⟩
  exact (d.inst 108 (by decide +kernel)).proof

private def moveV : Rule ((OpenB.elementary.change 5 108).change 4 107)
    (Empty.transport 108 3 107) := by
  have d : Seq [] (all 4 (imp (OpenB.elementary.change 5 108)
      (Empty.transport 108 3 4))) := ⟨.generalize 4 moveJ⟩
  exact (d.inst 107 (by decide +kernel)).proof

private def moveD : Rule renamed (Empty.transport 108 D 107) := by
  have d : Seq [] (all 3 (imp ((OpenB.elementary.change 5 108).change 4 107)
      (Empty.transport 108 3 107))) := ⟨.generalize 3 moveV⟩
  exact (d.inst D (by decide +kernel)).proof

private def transAt : Rule (valid 108 106) (Endpoint.trans 107) := by
  let p := valid 108 106
  let src := conj (OpenB.read (B.EmbeddingFormula.limit (106 : Fin 120)))
    (OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107))
  let dst := ((conj OpenB.low OpenB.domainStage).change 1 106).change 3 107
  have h : Seq [p] p := Seq.top
  have t : Seq [p] src := Seq.pair h.second.first h.second.second.first
  have a : Seq [p] (imp dst (Endpoint.trans 107)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 106
      (by decide)).inst 107 (by decide)
  exact (a.mp ((Seq.mp.liftTree (Alpha.sound 80 src dst (by decide +kernel))).mp t)).intro.proof

private def test := all 31 (all 41
  (imp (mem 31 D) (imp (edge K 31 41) (imp (vacuous 31) (vacuous 41)))))

private def emptyOnD : Rule (conj (valid 108 106) (agrees K 108)) test := by
  let p := conj (valid 108 106) (agrees K 108)
  let Γ := [edge K 31 41,mem 31 D,p]
  have h : Seq Γ p := Seq.top.weak.weak
  have a := (Seq.mp.liftTree transAt).mp h.first
  have m := (Seq.mp.liftTree lower).mp h.first.second.second.second.first
  have r := ((Seq.mp.liftTree moveD).mp m).mp a
  have w : Seq Γ (imp (mem 31 D) (all 105 (iff (edge K 31 105) (edge 108 31 105)))) :=
    h.second.inst 31 (by decide)
  have y : Seq Γ (iff (edge K 31 41) (edge 108 31 41)) :=
    (w.mp Seq.top.weak).inst 41 (by decide)
  have v : Seq Γ (iff (EntryCanon.query 108 31 41) (edge 108 31 41)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 31 (by decide)).inst 41 (by decide)
  have e := (r.spec.spec.mp Seq.top.weak).mp (v.second.mp (y.first.mp Seq.top))
  have f := Seq.gen 41 e.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 31 f (fresh (by decide +kernel))).intro.proof

private def fromComparison : Rule (eligible K) Big.preservesEmpty := by
  let r := conj (valid 108 106) (conj (agrees K 108)
    (conj (edge K 27 106) (all 109 (imp (edge K 27 109) (eq 109 106)))))
  have h : Seq [r] r := Seq.top
  have t := (Seq.mp.liftTree emptyOnD).mp (Seq.pair h.first h.second.first)
  have w : Seq [r] Big.preservesEmpty := Alpha.convert t (by decide)
  exact (Height.unpack [106,107,108] w (by decide)).intro.proof

def preservesEmpty : Rule (conj poolLaw (mem K pool)) Big.preservesEmpty := by
  let p := conj poolLaw (mem K pool)
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (iff (mem K pool) (conj (mem K 84) (eligible K))) :=
    h.first.inst K (by decide)
  exact ((Seq.mp.liftTree fromComparison).mp (t.first.mp h.second).second).intro.proof

end LTF.UG3.MapCells
