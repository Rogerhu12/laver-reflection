import LTF.C.FixedStages
import LTF.C.OrdinalIndex
import LTF.C.TruncatedMap

/-! Discharge the hierarchy premises at the two named endpoints of
the embedding formula. The assertions about cuts quantify over the
small set, cutoff, unrestricted graph and proposed range. -/
namespace LTF.C.Hilbert.FixedCut
open Formula EntryCanon OpenB
open RankRule (H)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def available (v : Nat) := conj (mem 50 v) (conj (LevelQuery.cells 50)
  (conj Truncated.bounds (conj (Coordinate.total 52 51) TruncatedMap.rangeOn)))
def cut (v : Nat) := all 50 (all 51 (all 52 (all 54
  (imp (available v) (TruncatedMap.output.change 31 v)))))
def facts (i v : Nat) := conj (all 34 (imp (mem 34 i) (mem 34 v)))
  (conj (LevelSubset.result.change 31 v) (cut v))
def atLevel (i v h : Nat) := imp (Endpoint.trans i) (imp (succAt i 6)
  (imp (LevelQuery.function h) (imp (query h i v)
  (imp (Endpoint.rule h) (facts i v)))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def closure : Tree (imp LevelSubset.input (cut 31)) := by
  let Γ := [available 31,LevelSubset.input]
  have s : Seq Γ LevelSubset.input := Seq.top.weak
  have a : Seq Γ (available 31) := Seq.top
  have d : Seq Γ Truncated.context :=
    Seq.pair s (Seq.pair a.first (Seq.pair a.second.first a.second.second.first))
  have y := (Seq.mp.liftTree TruncatedMap.derive).mp (Seq.pair d a.second.second.second)
  have z := Seq.gen 52 (Seq.gen 54 y.intro (fresh (by decide))) (fresh (by decide))
  unfold cut
  rw [change_same]
  exact (Seq.gen 50 (Seq.gen 51 z (fresh (by decide))) (fresh (by decide))).intro.proof

private def top : Tree (atLevel 30 31 H) := by
  let Γ := [Endpoint.rule H,query H 30 31,LevelQuery.function H,succAt 30 6,Endpoint.trans 30]
  have a : Seq Γ (Endpoint.trans 30) := Seq.top.weak.weak.weak.weak
  have b : Seq Γ (succAt 30 6) := Seq.top.weak.weak.weak
  have c : Seq Γ (LevelQuery.function H) := Seq.top.weak.weak
  have d : Seq Γ LevelSubset.input := Seq.pair Seq.top Seq.top.weak
  have t : Seq Γ RankPair.total := by
    apply Seq.gen 36 _ (fresh (by decide))
    apply Seq.intro
    have u : Seq Γ (iff (mem 36 6) (imp (neg (mem 36 30)) (eq 36 30))) :=
      b.inst 36 (by decide)
    have e : Seq (mem 36 30 :: Γ) (mem 36 6) :=
      u.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top))
    apply Seq.obtainEx (c.spec.weak.mp e) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 Seq.top.first
  have x := (Seq.mp.liftTree OrdinalIndex.derive).mp (Seq.pair a (Seq.pair t d))
  have y := (Seq.mp.liftTree LevelSubset.derive).mp d
  have z := (Seq.mp.liftTree closure).mp d
  have q : Seq Γ (facts 30 31) := by
    unfold facts
    rw [change_same]
    exact Seq.pair x (Seq.pair y z)
  exact q.intro.intro.intro.intro.intro.proof

private def general := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize H top))

private def lowRule : Tree (atLevel 1 3 7) := by
  have a : Seq [] (all 30 (all 31 (all H (atLevel 30 31 H)))) := ⟨general⟩
  exact (((a.inst 1 (by decide)).inst 3 (by decide)).inst 7 (by decide)).proof

private def highRule : Tree (atLevel 2 4 7) := by
  have a : Seq [] (all 30 (all 31 (all H (atLevel 30 31 H)))) := ⟨general⟩
  exact (((a.inst 2 (by decide)).inst 4 (by decide)).inst 7 (by decide)).proof

def domain : Tree (imp (conj low domainStage) (facts 1 3)) := by
  let p := conj low domainStage
  let body := topCore 1 3
  have h : Seq [p] p := Seq.top
  have l : Seq [p] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide)
  have f : Seq [p] (ex 6 (ex 7 body)) := h.second
  have z : Seq [p] (facts 1 3) := by
    apply Seq.obtainEx f _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [body,ex 7 body,p]
    have u : Seq Γ body := Seq.top
    have m : Seq Γ (LevelQuery.function 7) := Alpha.convert u.second.first.second (by decide)
    have q : Seq Γ (query 7 1 3) := Alpha.convert u.second.second.first (by decide)
    have r : Seq Γ (Endpoint.rule 7) :=
      (Seq.mp.liftTree (Alpha.sound 64 (OpenB.read (LTF.B.ArithGraph.univ (LTF.B.ArithGraph.univ
        (LTF.B.ArithGraph.arr (LTF.B.ArithGraph.entry (7 : Fin 10) 8 9)
          (LTF.B.EmbeddingFormula.rankRule 7 8 9))))) (Endpoint.rule 7) (by decide))).mp u.second.second.second
    exact (((((Seq.mp.liftTree lowRule).mp l.weak.weak).mp u.first).mp m).mp q).mp r
  exact z.intro.proof

theorem domainPrf :
    LTF.B.Prf .zf (code domain) (toB (imp (conj low domainStage) (facts 1 3))).code = true :=
  checked domain

#check domainPrf
#print axioms domainPrf

def target : Tree (imp (conj high targetStage) (facts 2 4)) := by
  let p := conj high targetStage
  let body := topCore 2 4
  have h : Seq [p] p := Seq.top
  have l : Seq [p] (Endpoint.trans 2) := Alpha.convert h.first.first.first (by decide)
  have f : Seq [p] (ex 6 (ex 7 body)) := h.second
  have z : Seq [p] (facts 2 4) := by
    apply Seq.obtainEx f _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [body,ex 7 body,p]
    have u : Seq Γ body := Seq.top
    have m : Seq Γ (LevelQuery.function 7) := Alpha.convert u.second.first.second (by decide)
    have q : Seq Γ (query 7 2 4) := Alpha.convert u.second.second.first (by decide)
    have r : Seq Γ (Endpoint.rule 7) :=
      (Seq.mp.liftTree (Alpha.sound 64 (OpenB.read (LTF.B.ArithGraph.univ (LTF.B.ArithGraph.univ
        (LTF.B.ArithGraph.arr (LTF.B.ArithGraph.entry (7 : Fin 10) 8 9)
          (LTF.B.EmbeddingFormula.rankRule 7 8 9))))) (Endpoint.rule 7) (by decide))).mp u.second.second.second
    exact (((((Seq.mp.liftTree highRule).mp l.weak.weak).mp u.first).mp m).mp q).mp r
  exact z.intro.proof

theorem targetPrf :
    LTF.B.Prf .zf (code target) (toB (imp (conj high targetStage) (facts 2 4))).code = true :=
  checked target

#check targetPrf
#print axioms targetPrf

end LTF.C.Hilbert.FixedCut
