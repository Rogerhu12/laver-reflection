import LTF.C.InternalCut

/-! Initial pieces of the actual hierarchy are sets in the source.
Given a level A at index i, the restriction to i has values in A.
This uses the hierarchy equation and does not assume the hierarchy
itself belongs to the source. -/
namespace LTF.C.Hilbert.RankCut
open Formula EntryCanon OpenB RankRule LTF
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def graph (h : Nat) := conj (Nested.graph h) (Coordinate.total h 1)
def point := conj (mem 51 1) (query H 51 54)
def bound := TruncatedMap.rangeOn.change 52 H
def restriction := (TruncatedMap.output.change 31 3).change 52 H
def levels := all 51 (all 54 (imp point (conj (mem 54 3) restriction)))
def result := ex H (conj (graph H) levels)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def function : Tree (imp (succAt 1 6) (imp (LevelQuery.function 7)
    (Coordinate.total 7 1))) := by
  let Γ := [mem 36 1,LevelQuery.function 7,succAt 1 6]
  have f : Seq Γ (LevelQuery.function 7) := Seq.top.weak
  have d : Seq Γ (succAt 1 6) := Seq.top.weak.weak
  have i : Seq Γ (mem 36 1) := Seq.top
  have a : Seq Γ (iff (mem 36 6) (imp (neg (mem 36 1)) (eq 36 1))) :=
    d.inst 36 (by decide)
  have u := a.second.mp (Seq.intro (Seq.boom i.weak Seq.top))
  exact (Seq.gen 36 (f.spec.mp u).intro (fresh (by decide))).intro.intro.proof

private def hierarchy : Tree (imp domainStage (ex H (graph H))) := by
  let body := topCore 1 3
  have f : Seq [domainStage] (ex 6 (ex 7 body)) := Seq.top
  have t : Seq [domainStage] (ex 7 (graph 7)) := by
    apply Seq.obtainEx f _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [body,ex 7 body,domainStage]
    have u : Seq Γ body := Seq.top
    have m : Seq Γ (LevelQuery.function 7) := Alpha.convert u.second.first.second (by decide)
    have q : Seq Γ (query 7 1 3) := Alpha.convert u.second.second.first (by decide)
    have r : Seq Γ (Endpoint.rule 7) :=
      (Seq.mp.liftTree (Alpha.sound 64 (OpenB.read (B.ArithGraph.univ (B.ArithGraph.univ
        (B.ArithGraph.arr (B.ArithGraph.entry (7 : Fin 10) 8 9)
          (B.EmbeddingFormula.rankRule 7 8 9))))) (Endpoint.rule 7) (by decide))).mp u.second.second.second
    have y := ((Seq.mp.liftTree function).mp u.first).mp m
    have e : Seq Γ (all 36 (imp (mem 36 1) (ex 37 (query 7 36 37)))) := by
      apply Seq.gen 36 _ (fresh (by decide))
      apply Seq.intro
      apply Seq.obtainEx (y.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
      exact Seq.witness 37 Seq.top.first
    exact Seq.witness 7 (Seq.pair (Seq.pair r (Seq.pair q e)) y)
  have k : Seq [domainStage] (ex H (graph H)) :=
    (Seq.mp.liftTree (Alpha.sound 64 (ex 7 (graph 7)) (ex H (graph H)) (by decide))).mp t
  exact k.intro.proof

private def small : Tree (imp (graph H) (imp point (mem 54 3))) := by
  let Γ := [point,graph H]
  have h : Seq Γ (graph H) := Seq.top.weak
  have p : Seq Γ point := Seq.top
  have r : Seq Γ (iff (mem 54 3) (RankPair.test 1 54)) :=
    (h.first.first.spec.spec.mp h.first.second.first).inst 54 (by decide)
  have s : Seq Γ (sub 54 54) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have a : Seq Γ (ex 13 (RankPair.earlier 1 54 51 13)) := by
    let n := all 13 (neg (RankPair.earlier 1 54 51 13))
    have w : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair p.first (Seq.pair p.second s)).weak (w.inst 54 (by decide))
  have z : Seq Γ (RankPair.test 1 54) := by
    let n := all 2 (neg (ex 13 (RankPair.earlier 1 54 2 13)))
    have w : Seq (n::Γ) n := Seq.top
    exact Seq.deny a.weak (w.inst 51 (by decide))
  exact (r.second.mp z).intro.intro.proof

private def range : Tree (imp (graph H) (imp point bound)) := by
  let Γ := [query H 37 38,mem 37 51,point,graph H]
  have h : Seq Γ (graph H) := Seq.top.weak.weak.weak
  have p : Seq Γ point := Seq.top.weak.weak
  have q : Seq Γ (imp (query H 51 54) (RankPair.rule 51 54)) :=
    (h.first.first.inst 51 (by decide)).inst 54 (by decide)
  have r : Seq Γ (iff (mem 38 54) (RankPair.test 51 38)) :=
    (q.mp p.second).inst 38 (by decide)
  have s : Seq Γ (sub 38 38) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have a : Seq Γ (ex 13 (RankPair.earlier 51 38 37 13)) := by
    let n := all 13 (neg (RankPair.earlier 51 38 37 13))
    have w : Seq (n::Γ) n := Seq.top
    have z : Seq Γ (RankPair.earlier 51 38 37 38) :=
      Seq.pair Seq.top.weak (Seq.pair Seq.top s)
    exact Seq.deny z.weak (w.inst 38 (by decide))
  have z : Seq Γ (RankPair.test 51 38) := by
    let n := all 2 (neg (ex 13 (RankPair.earlier 51 38 2 13)))
    have w : Seq (n::Γ) n := Seq.top
    exact Seq.deny a.weak (w.inst 37 (by decide))
  have l := Seq.gen 38 (r.second.mp z).intro (fresh (by decide))
  exact (Seq.gen 37 l.intro (fresh (by decide))).intro.intro.proof

def ready := conj (Endpoint.trans 1) (conj (all 34 (imp (mem 34 1) (mem 34 3)))
  (Envelope.allCuts 3))

private def each : Tree (imp ready (imp (graph H) levels)) := by
  let Γ := [point,graph H,ready]
  have p : Seq Γ point := Seq.top
  have g : Seq Γ (graph H) := Seq.top.weak
  have h : Seq Γ ready := Seq.top.weak.weak
  have u : Seq Γ (imp (mem 51 1) (mem 51 3)) := h.second.first.inst 51 (by decide)
  have a : Seq Γ (imp (mem 51 1) (all 41 (imp (mem 41 51) (mem 41 1)))) :=
    h.first.inst 51 (by decide)
  have w : Seq Γ (imp (mem 36 51) (mem 36 1)) := (a.mp p.first).inst 36 (by decide)
  have y : Seq Γ (Coordinate.total H 51) :=
    Seq.gen 36 (Seq.intro (g.second.spec.weak.mp (w.weak.mp Seq.top))) (fresh (by decide))
  have b := ((Seq.mp.liftTree small).mp g).mp p
  have z := ((Seq.mp.liftTree range).mp g).mp p
  have e : Seq Γ (imp (conj (Envelope.bounds 3) (conj (Coordinate.total H 51) bound)) restriction) :=
    (h.second.second.spec.inst H (by decide)).spec
  have v := e.mp (Seq.pair (Seq.pair (u.mp p.first) b) (Seq.pair y z))
  have q := Seq.gen 54 (Seq.pair b v).intro (fresh (by decide))
  exact (Seq.gen 51 q (fresh (by decide))).intro.intro.proof

def derive : Tree (imp (conj low domainStage) result) := by
  let p := conj low domainStage
  have h : Seq [p] p := Seq.top
  have f : Seq [p] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide)
  have a := (Seq.mp.liftTree FixedCut.domain).mp h
  have b := (Seq.mp.liftTree InternalCut.domain).mp h
  have k := (Seq.mp.liftTree each).mp (Seq.pair f (Seq.pair a.first b.second))
  have z : Seq [p] result := by
    apply Seq.obtainEx ((Seq.mp.liftTree hierarchy).mp h.second) _ (fresh (by decide)) (by decide)
    exact Seq.witness H (Seq.pair Seq.top (k.weak.mp Seq.top))
  exact z.intro.proof

theorem derivePrf : B.Prf .zf (code derive)
    (toB (imp (conj low domainStage) result)).code = true := checked derive
#check derivePrf
#print axioms derivePrf
end LTF.C.Hilbert.RankCut
