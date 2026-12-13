import LTF.UG2.Column
import LTF.UG2.LowOuter

/-! G14. Bound the lifted graph and its ordinal using the actual target
of the left representative. The rank-index argument is adapted from
Column/Limit and uses the same hierarchy induction. -/
namespace LTF.UG2.HighProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered valid)
open Height (K j)
open RankRule (H)
open Relation (fresh)
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

private def targetData := conj (Column.RankHeight.frame 90)
  (conj (LimitPair.down.change 30 90) ((OpenB.domainStage.change 1 90).change 3 91))

private def ordinalTest : Rule targetData (Column.RankHeight.test 90 91) := by
  have h : Seq [targetData] targetData := Seq.top
  let p := ((Nested.graph H).change 1 90).change 3 91
  have g : Seq [targetData] (imp ((OpenB.domainStage.change 1 90).change 3 91) (ex H p)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 Nested.hierarchy))).inst 90
      (by decide)).inst 91 (by decide)
  have r : Seq [targetData] (Column.RankHeight.test 90 91) := by
    apply Seq.obtainEx (g.mp h.second.second) _ (fresh (by decide)) (by decide)
    let Γ := [p,targetData]
    have k : Seq Γ p := Seq.top
    have u : Seq Γ (imp (conj (Column.RankHeight.frame 90)
        (conj (LimitPair.down.change 30 90) RankBridge.raw)) (Column.RankHeight.good 90)) :=
      (Seq.mp.liftTree (.generalize 30 Column.RankHeight.derive)).inst 90 (by decide)
    have w := u.mp (Seq.pair h.first.weak (Seq.pair h.second.first.weak k.first))
    have t : Seq Γ (imp (EntryCanon.query H 90 91) (Column.RankHeight.test 90 91)) :=
      w.inst 91 (by decide)
    exact t.mp k.second.first
  exact r.intro.proof

private def eta : Rule layered targetData := by
  have h : Seq [layered] layered := Seq.top
  have l := h.second.first.second.second
  have t : Seq [layered] (Endpoint.trans 90) := Alpha.convert l.first.first (by decide)
  have q : Seq [layered] (Column.RankHeight.linear 90) :=
    Alpha.convert l.first.second.second (by decide)
  have d : Seq [layered] (LimitPair.down.change 30 90) :=
    Alpha.convert l.first.second.first (by decide)
  let a := OpenB.read (LTF.B.EmbeddingFormula.rankStage (90 : Fin 100) 91)
  let b := (OpenB.domainStage.change 1 90).change 3 91
  have v : Seq [layered] b :=
    (Seq.mp.liftTree (Alpha.sound 96 a b (by decide +kernel))).mp h.second.second.second.first
  exact (Seq.pair (Seq.pair t q) (Seq.pair d v)).intro.proof

private def upper : Rule layered (Endpoint.trans 84) := by
  let a := conj (OpenB.read (LTF.B.EmbeddingFormula.limit (82 : Fin 100)))
    (OpenB.read (LTF.B.EmbeddingFormula.rankStage (82 : Fin 100) 84))
  let b := ((conj OpenB.low OpenB.domainStage).change 1 82).change 3 84
  have h : Seq [layered] layered := Seq.top
  have g := h.first.second.first
  have u : Seq [layered] a := Seq.pair g.first g.second.second.second.second.first
  have t : Seq [layered] (imp b (Endpoint.trans 84)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 82
      (by decide)).inst 84 (by decide)
  exact (t.mp ((Seq.mp.liftTree (Alpha.sound 96 a b (by decide +kernel))).mp u)).intro.proof

private def target := (valid 108 1).change 107 290
private def inside := all 120 (imp (mem 120 290) (mem 120 91))
private def compare : Rule layered (imp target inside) := by
  have t : Seq [] (imp layered (imp target inside)) :=
    ((Seq.mp.liftTree (.generalize 106 (.generalize 107 LowProof.included))).inst
      1 (by decide +kernel)).inst 290 (by decide +kernel)
  exact t.proof

def located : Rule layered (imp Small.actual
    (imp (mem K 290) (imp (mem j 290) (imp (Small.ordinal j)
      (conj (mem K 84) (mem j 90)))))) := by
  let Γ := [Small.ordinal j,mem j 290,mem K 290,Small.actual,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak.weak
  have a : Seq Γ Small.actual := Seq.top.weak.weak.weak
  have q := ((Seq.mp.liftTree compare).mp h).mp a.first
  have t : Seq Γ (imp (mem K 290) (mem K 91)) := q.inst K (by decide)
  have s : Seq Γ (imp (mem j 290) (mem j 91)) := q.inst j (by decide)
  have l := ((Seq.mp.liftTree upper).mp h).inst 91 (by decide)
  have e : Seq Γ (imp (mem K 91) (mem K 84)) :=
    (l.mp h.second.second.second.second.second).inst K (by decide)
  have u := (Seq.mp.liftTree ordinalTest).mp ((Seq.mp.liftTree eta).mp h)
  have w : Seq Γ (imp (mem j 91) (imp (Small.ordinal j) (mem j 90))) :=
    u.inst j (by decide)
  exact (Seq.pair (e.mp (t.mp Seq.top.weak.weak))
    ((w.mp (s.mp Seq.top.weak)).mp Seq.top)).intro.intro.intro.intro.intro.proof

end LTF.UG2.HighProof
