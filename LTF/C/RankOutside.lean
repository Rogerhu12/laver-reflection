import LTF.C.Height
import LTF.C.IdentityDiagonal

/-! If an index belongs to its own stage, the rank rule supplies a
smaller such index. Foundation on this class inside the successor
domain excludeIndexs the endpoint. -/
namespace LTF.C.Hilbert.RankOutside
open Formula LTF
open EntryCanon (query)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def hit (i v : Nat) := conj (query 20 i v) (mem i v)
private def bad := ex 3 (hit 0 3)
private def basis := conj (Endpoint.rule 20) (transitive bad.domain)
private def smaller := conj (mem 2 1) (conj (query 20 2 13) (RankRule.sub 1 13))

private def down : Tree (imp basis (Descent.down bad)) := by
  let Γ := [bad.meets 1,basis]
  have h : Seq Γ basis := Seq.top.weak
  have m : Seq Γ (bad.meets 1) := Seq.top
  have r := h.second.spec.mp m.first
  have d : Seq Γ (Descent.smaller bad) := by
    apply Seq.obtainEx m.second _ (fresh (by decide)) (by decide)
    let Δ := hit 1 3 :: Γ
    have t : Seq Δ (hit 1 3) := Seq.top
    have q : Seq Δ (iff (mem 1 3) (Height.block [2,13] smaller)) :=
      (h.first.spec.spec.weak.mp t.first).inst 1 (by decide)
    have b : Seq (smaller::Δ) smaller := Seq.top
    have v : Seq (smaller::Δ) (mem 2 13) := (b.second.second.inst 2 (by decide)).mp b.first
    have e : Seq (smaller::Δ) (bad.change 0 2) :=
      Alpha.convert (Seq.witness 13 (Seq.pair b.second.first v)) (by decide)
    have w : Seq (smaller::Δ) (Descent.smaller bad) :=
      Seq.witness 2 (Seq.pair b.first (Seq.pair (r.spec.weak.weak.mp b.first) e))
    exact (Height.unpack [2,13] w (by decide)).intro.mp (q.first.mp t.second)
  exact (Seq.gen 1 d.intro (fresh (by decide))).intro.proof

private def excludeIndex : Tree (imp basis (imp (mem 27 bad.domain)
    (imp (query 20 27 30) (neg (mem 27 30))))) := by
  let Γ := [mem 27 30,query 20 27 30,mem 27 bad.domain,basis]
  have h : Seq Γ basis := Seq.top.weak.weak.weak
  have m : Seq Γ (mem 27 bad.domain) := Seq.top.weak.weak
  have b : Seq Γ (hit 27 30) := Seq.pair Seq.top.weak Seq.top
  have e : Seq Γ (bad.change 0 27) := Alpha.convert (Seq.witness 30 b) (by decide)
  have a : Seq Γ bad.inhabited := by
    let p := all 0 (neg (conj (mem 0 bad.domain) bad))
    have z : Seq (p::Γ) p := Seq.top
    exact Seq.deny (Seq.pair m e).weak (z.inst 27 (by decide))
  have k := Descent.noDescent bad ⟨by decide,by decide,by decide,by decide,by decide⟩
  have n := (Seq.mp.liftTree k).mp ((Seq.mp.liftTree down).mp h)
  exact (Seq.deny a n).intro.intro.intro.proof

private def rawStage := OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30)
private def stage := conj (succAt 27 23)
  (conj (OpenB.read (B.EmbeddingFormula.functionOn (20 : Fin 100) 23))
    (conj (query 20 27 30) (Endpoint.rule 20)))
private def existsStage := ex 23 (ex 20 stage)
private theorem stageNames : Alpha.check 96 rawStage existsStage = true := by decide +kernel

def outside : Tree (imp rankData (neg (mem 27 30))) := by
  have h : Seq [rankData] rankData := Seq.top
  have l : Seq [rankData] (transitive 27) := Alpha.convert h.first.first.first (by decide +kernel)
  have u := (Seq.mp.liftTree (Alpha.sound 96 rawStage existsStage stageNames)).mp h.second
  let q := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
  have s : Seq [rankData] (imp (transitive 27) (imp (succAt 27 23)
      (conj (transitive 23) (mem 27 23)))) :=
    ((Seq.mp.liftTree q).inst 27 (by decide)).inst 23 (by decide)
  have d : Seq [stage,rankData] stage := Seq.top
  have k := (s.mp l).weak.mp d.first
  have r := (((Seq.mp.liftTree excludeIndex).mp (Seq.pair d.second.second.second k.first)).mp k.second).mp
    d.second.second.first
  exact ((Height.unpack [23,20] r (by decide +kernel)).intro.mp u).intro.proof

#check outside
#print axioms outside
end LTF.C.Hilbert.RankOutside
