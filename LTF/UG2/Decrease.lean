import LTF.UG2.Column
import LTF.UG2.Certificate
import LTF.UG2.Relation

/-! G17. A strict bound for the value of K at the old domain height.
Read the ordinal j in the actual target of the left representative
by the rank-index argument of Column/Limit. The cover at gamma then
places the required value below the original height. -/
namespace LTF.UG2.HighProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (carrierData)
open Height (i j K)
open Descent (edge)
open RankRule (H)
open LTF.UG2.Relation (fresh)
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

private def heightData := conj (Column.RankHeight.frame 1)
  (conj (LimitPair.down.change 30 1) (OpenB.domainStage.change 3 290))

private def heightInfo : Rule Column.actual heightData := by
  have h : Seq [Column.actual] Column.actual := Seq.top
  have o := h.first.second.first.first
  have a : Seq [Column.actual] (Endpoint.trans 1) := Alpha.convert o.first (by decide)
  have b : Seq [Column.actual] (Column.RankHeight.linear 1) :=
    Alpha.convert o.second.second (by decide)
  have c : Seq [Column.actual] (LimitPair.down.change 30 1) :=
    Alpha.convert o.second.first (by decide)
  let p := (OpenB.read (LTF.B.EmbeddingFormula.rankStage (1 : Fin 120) 107)).change 107 290
  have v : Seq [Column.actual] p := h.first.second.second.first
  have d : Seq [Column.actual] (OpenB.domainStage.change 3 290) :=
    (Seq.mp.liftTree (Alpha.sound 96 p (OpenB.domainStage.change 3 290) (by decide +kernel))).mp v
  exact (Seq.pair (Seq.pair a b) (Seq.pair c d)).intro.proof

private def ordinals : Rule heightData (Column.RankHeight.test 1 290) := by
  have h : Seq [heightData] heightData := Seq.top
  let p := (Nested.graph H).change 3 290
  have g : Seq [heightData] (imp (OpenB.domainStage.change 3 290) (ex H p)) :=
    (Seq.mp.liftTree (.generalize 3 Nested.hierarchy)).inst 290 (by decide)
  have r : Seq [heightData] (Column.RankHeight.test 1 290) := by
    apply Seq.obtainEx (g.mp h.second.second) _ (fresh (by decide)) (by decide)
    let Γ := [p,heightData]
    have k : Seq Γ p := Seq.top
    have u : Seq Γ (imp (conj (Column.RankHeight.frame 1)
        (conj (LimitPair.down.change 30 1) RankBridge.raw)) (Column.RankHeight.good 1)) :=
      (Seq.mp.liftTree (.generalize 30 Column.RankHeight.derive)).inst 1 (by decide)
    have w := u.mp (Seq.pair h.first.weak (Seq.pair h.second.first.weak k.first))
    have t : Seq Γ (imp (EntryCanon.query H 1 290) (Column.RankHeight.test 1 290)) :=
      w.inst 290 (by decide)
    exact t.mp k.second.first
  exact r.intro.proof

private def descend : Rule heightData (imp (mem j 290) (imp (Small.ordinal j)
    (imp (ex 2 (conj (edge K 27 2) (mem 2 j)))
      (ex 2 (conj (edge K 27 2) (mem 2 1)))))) := by
  let p := conj (edge K 27 2) (mem 2 j)
  let Γ := [p,Small.ordinal j,mem j 290,heightData]
  have h : Seq Γ heightData := Seq.top.weak.weak.weak
  have q : Seq Γ (imp (mem j 290) (imp (Small.ordinal j) (mem j 1))) :=
    ((Seq.mp.liftTree ordinals).mp h).inst j (by decide)
  have m := (q.mp Seq.top.weak.weak).mp Seq.top.weak
  have t : Seq Γ (imp (mem 2 j) (mem 2 1)) :=
    ((h.first.first.inst j (by decide)).mp m).inst 2 (by decide)
  have a : Seq Γ p := Seq.top
  have d := Seq.witness 2 (Seq.pair a.first (t.mp a.second))
  exact (Height.unpack [2] d (by decide)).intro.intro.intro.intro.proof

def decrease : Rule carrierData (imp Column.sample (imp Small.high (imp (mem j 290)
    (ex 2 (conj (edge K 27 2) (mem 2 1)))))) := by
  let Γ := [mem j 290,Small.high,Column.sample,carrierData]
  have a : Seq Γ Column.sample := Seq.top.weak.weak
  have h : Seq Γ Small.high := Seq.top.weak
  have m : Seq Γ (mem 27 i) := a.second.second.second.second.second.second.second.second
  have v := (Seq.mp.liftTree heightInfo).mp a.second.first
  have u := (((Seq.mp.liftTree descend).mp v).mp Seq.top).mp h.second.first
  exact (u.mp (h.second.second.first.spec.mp m)).intro.intro.intro.intro.proof

end LTF.UG2.HighProof
