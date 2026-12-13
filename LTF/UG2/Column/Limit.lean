/- Adapted for the G14 column construction from LTF/UG3/Limit.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Images
import LTF.UG2.Column.RankHeight

namespace LTF.UG2.Column.Interpolation
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (small j)
open RankRule (H)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def smallTarget := conj (RankHeight.frame 1)
  (conj (LimitPair.down.change 30 1) (OpenB.domainStage.change 3 107))

private def levels : Rule actual smallTarget := by
  have h : Seq [actual] actual := Seq.top
  have o := h.first.second.first.first
  have a : Seq [actual] (Endpoint.trans 1) := Alpha.convert o.first (by decide)
  have b : Seq [actual] (RankHeight.linear 1) := Alpha.convert o.second.second (by decide)
  have c : Seq [actual] (LimitPair.down.change 30 1) := Alpha.convert o.second.first (by decide)
  let p := OpenB.read (B.EmbeddingFormula.rankStage (1 : Fin 120) 107)
  have v : Seq [actual] p := h.first.second.second.first
  have d : Seq [actual] (OpenB.domainStage.change 3 107) :=
    (Seq.mp.liftTree (Alpha.sound 96 p (OpenB.domainStage.change 3 107) (by decide))).mp v
  exact (Seq.pair (Seq.pair a b) (Seq.pair c d)).intro.proof

private def indicesInside : Rule smallTarget (RankHeight.test 1 107) := by
  have h : Seq [smallTarget] smallTarget := Seq.top
  let p := (Nested.graph H).change 3 107
  have g : Seq [smallTarget] (imp (OpenB.domainStage.change 3 107) (ex H p)) :=
    (Seq.mp.liftTree (.generalize 3 Nested.hierarchy)).inst 107 (by decide)
  have r : Seq [smallTarget] (RankHeight.test 1 107) := by
    apply Seq.obtainEx (g.mp h.second.second) _ (fresh (by decide)) (by decide)
    let Γ := [p,smallTarget]
    have k : Seq Γ p := Seq.top
    have u : Seq Γ (imp (conj (RankHeight.frame 1)
        (conj (LimitPair.down.change 30 1) RankBridge.raw)) (RankHeight.good 1)) :=
      (Seq.mp.liftTree (.generalize 30 RankHeight.derive)).inst 1 (by decide)
    have w := u.mp (Seq.pair h.first.weak (Seq.pair h.second.first.weak k.first))
    have t : Seq Γ (imp (EntryCanon.query H 1 107) (RankHeight.test 1 107)) :=
      w.inst 107 (by decide)
    exact t.mp k.second.first
  exact r.intro.proof

def ordinalImages := all small (all j (imp (earlier small j) (RankHeight.ordinal j)))

private def ordinalBound : Rule (conj inside (RankHeight.test 1 107))
    (imp ordinalImages imageBound) := by
  let p := conj inside (RankHeight.test 1 107)
  let Γ := [earlier small j,ordinalImages,p]
  have h : Seq Γ p := Seq.top.weak.weak
  have o : Seq Γ ordinalImages := Seq.top.weak
  have t : Seq Γ (imp (mem j 107) (imp (RankHeight.ordinal j) (mem j 1))) :=
    h.second.inst j (by decide)
  have r := (t.mp (h.first.spec.spec.mp Seq.top)).mp (o.spec.spec.mp Seq.top)
  have s := Seq.gen small (Seq.gen j r.intro (fresh (by decide))) (fresh (by decide))
  exact s.intro.intro.proof

/-- The remaining test here is preservation of the two transitivity
    clauses by the elementary map. Membership in the target rank and
    conversion from that rank to an ordinal inequality are proved. -/
def boundAtSource : Rule opened (imp ordinalImages imageBound) := by
  have h : Seq [opened] opened := Seq.top
  have d : Seq [opened] actual := h.second.second.first.second.second.second.first
  have b := (Seq.mp.liftTree (LTF.U1.cut levels indicesInside)).mp d
  exact ((Seq.mp.liftTree ordinalBound).mp (Seq.pair ((Seq.mp.liftTree onIndices).mp h) b)).intro.proof

end LTF.UG2.Column.Interpolation
