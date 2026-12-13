import LTF.UG3.LevelTest

/-! A limit height in a limit level lies below its ordinal height.
Consequently the exact rank value, even when not assumed to belong
to that level in advance, belongs to the same level. -/
namespace LTF.UG3.Inward.Ranks
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Square (rankData readyRank)
open RankRule (H)
open EntryCanon (query)
open Height (D)
set_option maxRecDepth 8192

private def indexTest : Rule rankData (RankHeight.test 27 D) := by
  have h : Seq [rankData] rankData := Seq.top
  have o := h.first.first
  have a : Seq [rankData] (Endpoint.trans 27) := Alpha.convert o.first (by decide)
  have b : Seq [rankData] (RankHeight.linear 27) := Alpha.convert o.second.second (by decide)
  have c : Seq [rankData] (LimitPair.down.change 30 27) := Alpha.convert o.second.first (by decide)
  have d : Seq [rankData] (imp (conj (RankHeight.frame 27) (conj (LimitPair.down.change 30 27)
      RankBridge.raw)) (RankHeight.good 27)) :=
    (Seq.mp.liftTree (.generalize 30 RankHeight.derive)).inst 27 (by decide)
  have y : Seq [rankData] (RankHeight.test 27 D) := by
    apply Seq.obtainEx ((Seq.mp.liftTree Square.rankWitness).mp h) _ (fresh (by decide)) (by decide)
    let Δ := [readyRank,rankData]
    have m : Seq Δ readyRank := Seq.top
    have w := d.weak.mp (Seq.pair (Seq.pair a.weak b.weak) (Seq.pair c.weak m.first.first))
    have t : Seq Δ (imp (query H 27 D) (RankHeight.test 27 D)) := w.inst D (by decide)
    exact t.mp m.first.second.first
  exact y.intro.proof

private def containsRank : Rule rankData (imp (mem 128 D) (imp (Narrow.level 128 121)
    (mem 121 D))) := by
  let Γ := [Narrow.level 128 121,mem 128 D,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak
  have v : Seq Γ (Narrow.level 128 121) := Seq.top
  have a : Seq Γ (Endpoint.trans 128) := Alpha.convert v.first.first.first (by decide)
  have b : Seq Γ (all 64 (imp (mem 64 128) (Endpoint.trans 64))) :=
    Alpha.convert v.first.first.second.first (by decide)
  have d : Seq Γ (imp (mem 128 D) (imp (RankHeight.ordinal 128) (mem 128 27))) :=
    ((Seq.mp.liftTree indexTest).mp h).inst 128 (by decide)
  have i := (d.mp Seq.top.weak).mp (Seq.pair a b)
  have s := ((Seq.mp.liftTree Square.innerLevels).mp h).spec.spec.mp (Seq.pair i v.second)
  exact s.first.intro.intro.intro.proof

def values : Tree (all 128 (all 121 (imp outer (imp (mem 128 200)
    (imp (Narrow.level 128 121) (mem 121 200)))))) := by
  have d := Seq.mp.liftTree (Δ:=[]) (.generalize 27 (.generalize D
    (.generalize 128 (.generalize 121 containsRank))))
  exact ((d.inst 201 (by decide)).inst 200 (by decide)).proof

end LTF.UG3.Inward.Ranks

namespace LTF.UG3.Inward
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open OpenB (read)
set_option maxRecDepth 8192

def sourceValue : Rule Ranks.outer (imp (mem 27 200) (imp (Narrow.level 27 68) (mem 68 200))) := by
  have d := Seq.mp.liftTree (Δ:=[]) Ranks.values
  exact ((d.inst 27 (by decide)).inst 68 (by decide)).proof
def targetValue : Rule Ranks.outer (imp (mem 106 200) (imp (Narrow.level 106 73) (mem 73 200))) := by
  have d := Seq.mp.liftTree (Δ:=[]) Ranks.values
  exact ((d.inst 106 (by decide)).inst 73 (by decide)).proof

def candidateLimit := read (B.EmbeddingFormula.limit (106 : Fin 120))
def candidateRank := read (B.EmbeddingFormula.rankStage (106 : Fin 120) 73)
def candidateValue : Rule Ranks.outer (imp (mem 106 200)
    (imp candidateLimit (imp candidateRank (mem 73 200)))) := by
  let Γ := [candidateRank,candidateLimit,mem 106 200,Ranks.outer]
  have o : Seq Γ Ranks.outer := Seq.top.weak.weak.weak
  have v : Seq Γ (conj candidateLimit candidateRank) := Seq.pair Seq.top.weak Seq.top
  have r : Rule (conj candidateLimit candidateRank) (Narrow.level 106 73) :=
    Alpha.sound 96 _ _ (by decide +kernel)
  have m := ((Seq.mp.liftTree targetValue).mp o).mp Seq.top.weak.weak
  exact (m.mp ((Seq.mp.liftTree r).mp v)).intro.intro.intro.intro.proof

def checkLimit : Rule Ranks.outer (imp (mem 106 200) (sameIn 200 candidateLimit)) := by
  let Γ := [mem 106 200,Ranks.outer]
  let lim := read (B.EmbeddingFormula.limit (106 : Fin 140))
  have m : Seq Γ (imp Ranks.outer (Endpoint.trans 200)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 201
      (by decide)).inst 200 (by decide)
  have b : Seq Γ (imp (Endpoint.trans 200) (imp (mem 106 200) (sameIn 200 lim))) :=
    (Seq.mp.liftTree (.generalize 64 Ranks.readLimit)).inst 106 (by decide)
  have f := (b.mp (m.mp Seq.top.weak)).mp Seq.top
  have s : Rule (sameIn 200 lim) (sameIn 200 candidateLimit) := Alpha.sound 120 _ _ (by decide)
  exact ((Seq.mp.liftTree s).mp f).intro.intro.proof

private def renameRank : Rule (sameIn 200 (Narrow.rank 106 73)) (sameIn 200 candidateRank) :=
  Alpha.sound 136 _ _ (by decide +kernel)

def checkRank (u : RankInputs) : Rule Ranks.outer (imp (mem 106 200)
    (imp (mem 73 200) (sameIn 200 candidateRank))) := by
  let Γ := [mem 73 200,mem 106 200,Ranks.outer]
  have o : Seq Γ Ranks.outer := Seq.top.weak.weak
  have t : Seq Γ (imp Ranks.outer (imp (mem 106 200) (imp (mem 73 200)
      (sameIn 200 (Narrow.rank 106 73))))) :=
    ((Seq.mp.liftTree (.generalize 64 (.generalize 68 (Ranks.rankTest u)))).inst 106
      (by decide)).inst 73 (by decide)
  have a := ((t.mp o).mp Seq.top.weak).mp Seq.top
  exact ((Seq.mp.liftTree renameRank).mp a).intro.intro.intro.proof

end LTF.UG3.Inward
