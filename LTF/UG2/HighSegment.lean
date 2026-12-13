import LTF.UG2.Column
import LTF.UG2.Space
import LTF.UG2.Canonical
import LTF.UG2.Focus
import LTF.UG2.Left
import LTF.UG2.Joint

/-! The upper level is high enough for every test on D. The small
rank and the large rank are initially presented by different graphs.
Use identification of levels before applying transitivity. -/
namespace LTF.UG2.HighWindow
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry (layered coords pieceAt layer)
open Height (F D V i segments inSquare)
open Descent (edge)
open Focus (sub)
open Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def upper := Small.level 35 40
private def lower := conj (mem 27 i) (Small.rank 27 30)

private def compare : Rule upper (imp lower (conj (mem D V) (Endpoint.trans D))) := by
  let a := all 27 (all D (imp Column.Square.rankData
    (all 128 (all 121 (imp (layer 128 121) (conj (mem 121 D) (Endpoint.trans 121)))))))
  let b := all i (all V (imp upper
    (all 27 (all D (imp lower (conj (mem D V) (Endpoint.trans D)))))))
  have s : Seq [] a :=
    ⟨.generalize 27 (.generalize D Column.Square.innerLevels)⟩
  have t : Seq [] b :=
    (Seq.mp.liftTree (Canonical.convert a b (by decide +kernel)
      (by decide +kernel) (by rfl))).mp s
  have h : Seq [upper] upper := Seq.top
  exact (t.spec.spec.weak.mp h).spec.spec.intro.proof

/-- Transitivity directly from the hierarchy witness, with the
rank and limit inputs at their original names. -/
private def trans : Rule (conj OpenB.low OpenB.domainStage) (Endpoint.trans 3) := by
  let base := conj OpenB.low OpenB.domainStage
  have h : Seq [base] base := Seq.top
  have t : Seq [base] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide)
  have s := (Seq.mp.liftTree Square.bareGraph).mp h.second
  have g : Seq [base] (Endpoint.atTop 1 3 RankRule.D RankRule.G) :=
    (((Seq.mp.liftTree Endpoint.both).inst 1 (by decide)).inst 3 (by decide)).spec.inst
      RankRule.G (by decide)
  have a : Seq [base] (Endpoint.trans 3) := by
    apply Seq.obtainEx s _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let p := Square.smallGraph 1 3 RankRule.D RankRule.G
    have k : Seq [p,ex RankRule.G p,base] p := Seq.top
    exact ((((g.mp t).weak.weak).mp k.first).mp k.second.second.first).mp k.second.second.second
  exact a.intro.proof

private def upperTrans := all 83 (imp (mem 83 V) (all 84 (imp (mem 84 83) (mem 84 V))))
private def transAt : Rule upper upperTrans := by
  let a := all 1 (all 3 (imp (conj OpenB.low OpenB.domainStage) (Endpoint.trans 3)))
  let b := all i (all V (imp upper upperTrans))
  have s : Seq [] a := ⟨.generalize 1 (.generalize 3 trans)⟩
  have t : Seq [] b := (Seq.mp.liftTree
    (Canonical.convert a b (by decide +kernel) (by decide +kernel) (by rfl))).mp s
  exact t.spec.spec.proof

def large : Rule (conj layered (conj (Small.level 35 40) (mem 27 i))) (sub D V) := by
  let p := conj layered (conj upper (mem 27 i))
  have h : Seq [p] p := Seq.top
  have s : Seq [p] (Small.rank 27 30) :=
    (Seq.mp.liftTree (Canonical.convert
      (OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30)) (Small.rank 27 30)
      (by decide +kernel) (by decide +kernel) (by rfl))).mp h.first.second.second.first
  have d := ((Seq.mp.liftTree compare).mp h.second.first).mp (Seq.pair h.second.second s)
  have t := (Seq.mp.liftTree transAt).mp h.second.first
  have k : Seq [p] (imp (mem D V) (sub D V)) :=
    t.inst D (by decide)
  have z := k.mp d.first
  exact z.intro.proof

private def span := conj layered (conj (coords 41) Column.Square.onDomain)
private def has := ex 17 (ex 18 Height.available)
private def short := conj (pieceAt 41 121 17) (conj (inSquare 121) (mem 17 D))

private def complete : Seq [short,inSquare D,span] has := by
  let Γ := [short,inSquare D,span]
  have p : Seq Γ short := Seq.top
  have h : Seq Γ span := Seq.top.weak.weak
  have c := ((Seq.mp.liftTree Joint.same).mp h.first).mp h.second.first
  have t : Seq Γ (iff Joint.registered Joint.common) := c.spec.spec.mp Seq.top.weak
  have w := t.second.mp (Seq.witness 121 (Seq.pair p.first p.second.first))
  have a : Seq Γ (imp (mem 17 D) (ex 123 (edge F 17 123))) :=
    h.second.second.inst 17 (by decide)
  have b : Seq Γ (ex 18 (edge F 17 18)) := Alpha.convert (a.mp p.second.second) (by decide)
  apply Seq.obtainEx b _ (fresh (by decide +kernel)) (by decide)
  exact Seq.witness 17 (Seq.witness 18 (Seq.pair w.weak Seq.top))

def filled : Rule (conj layered (conj (coords 41) Column.Square.onDomain)) Height.filled := by
  let Γ := [inSquare D,span]
  have h : Seq Γ span := Seq.top.weak
  have a := ((Seq.mp.liftTree Left.segments).mp h.first).spec.spec.mp Seq.top
  have b : Seq Γ (ex 121 (ex 17 short)) :=
    (Seq.mp.liftTree (Canonical.convert Left.available (ex 121 (ex 17 short))
      (by decide +kernel) (by decide +kernel) (by rfl))).mp a
  have d : Seq Γ has := (Height.unpack [121,17] complete (by decide +kernel)).intro.mp b
  exact (Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

end LTF.UG2.HighWindow
