import LTF.C.FastAlpha
import LTF.C.FibreGraph
import LTF.C.GeometryGenerators
import LTF.C.GeometrySuccessor

/-! Separate the carrier and supply every witness of G09.
The carrier and the height relation use the same pool. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Height (D clean)
open Descent (I H A)
open Stage (g elt)
open CutSet (power)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem carrierFresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def traceTest := conj (clean 110) (ex 111 (ColumnProof.represents 110))
private def rawTest := conj (all 55 (imp (mem 55 0) (Height.keep 55)))
  (ex 111 (ColumnProof.represents 0))
private def lawAtPower := all 110 (iff (elt 110) (conj (mem 110 60) traceTest))
private def separated := (ex rawTest.subset rawTest.defining).change rawTest.domain 60

private def separateCarrier : Tree (ex Stage.carrier lawAtPower) := by
  let p := rawTest
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have t : Seq [] separated := h.inst 60 (by decide +kernel)
  exact Tree.mp (FastAlpha.convert 256 separated (ex Stage.carrier lawAtPower) (by decide +kernel)) t.proof

private def traceLaw : Rule rankData (imp power (imp lawAtPower traces)) := by
  let Γ := [lawAtPower,power,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak
  have s : Seq Γ lawAtPower := Seq.top
  have a := ((Seq.mp.liftTree FibreGraph.traceBound).mp h).mp Seq.top.weak
  have x : Seq Γ (imp (elt 110) traceTest) := Seq.intro (s.spec.first.weak.mp Seq.top).second
  have y : Seq (traceTest::Γ) traceTest := Seq.top
  have z := s.spec.second.weak.mp (Seq.pair (a.weak.mp y.first) y)
  exact (Seq.gen 110 (Seq.pair x z.intro) (carrierFresh (by decide +kernel))).intro.intro.intro.proof

def traceSet : Rule rankData (ex Stage.carrier traces) := by
  have h : Seq [rankData] (ex 60 power) := Alpha.convert ((Seq.ax .power).inst D (by decide)) (by decide)
  have k : Seq [rankData] (imp power (imp lawAtPower traces)) := ⟨traceLaw⟩
  have d : Seq [rankData] (ex Stage.carrier traces) := by
    apply Seq.obtainEx h _ (carrierFresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree separateCarrier) _ (carrierFresh (by decide +kernel)) (by decide)
    exact Seq.witness Stage.carrier ((k.weak.weak.mp Seq.top.weak).mp Seq.top)
  exact d.intro.proof

def carrier : Rule poolData (Height.block [Stage.carrier,H,A,I,g] carrierData) := by
  have h : Seq [poolData] poolData := Seq.top
  have l : Seq [poolData] layered := h.first.first.first
  have r : Seq [poolData] rankData := Seq.pair l.second.first.first l.second.second.first
  have x := (Seq.mp.liftTree traceSet).mp r
  have y := (Seq.mp.liftTree generatorsAt).mp r
  have b : Seq [succAt 90 A,poolData] FibreGraph.basis :=
    Seq.pair r.weak (Seq.pair h.second.weak Seq.top)
  have f := (Seq.mp.liftTree FibreGraph.build).mp b
  have d : Seq [poolData] (Height.block [Stage.carrier,H,A,I,g] carrierData) := by
    apply Seq.obtainEx (Seq.mp.liftTree successorAt) _ (carrierFresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx f _ (carrierFresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx x.weak.weak _ (carrierFresh (by decide +kernel)) (by decide +kernel)
    let Γ := [traces,fibres,succAt 90 A,poolData]
    have t : Seq Γ traces := Seq.top
    have u : Seq Γ fibres := Seq.top.weak
    have a : Seq Γ (succAt 90 A) := Seq.top.weak.weak
    have c : Seq (generators::Γ) carrierData := Seq.pair h.weak.weak.weak.weak
      (Seq.pair t.weak (Seq.pair u.weak (Seq.pair a.weak Seq.top)))
    have w := Seq.witness I (Seq.witness g c)
    have v := (Height.unpack [I,g] w (by decide +kernel)).intro.mp y.weak.weak.weak
    exact Seq.witness Stage.carrier (Seq.witness H (Seq.witness A v))
  exact d.intro.proof

#check carrier
#print axioms carrier
end LTF.C.Hilbert.C2.Geometry
