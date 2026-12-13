import LTF.C.FixedStages

/-! The three terminal levels are obtained from a single hierarchy.
The hierarchy is bound at 20 so that slot 7 continues to name the
critical sequence throughout. -/
namespace LTF.C.Hilbert.Nested
open Formula EntryCanon OpenB
open RankRule (H sub)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def graph (h : Nat) := conj (Endpoint.rule h) (conj (query h 1 3)
  (all 36 (imp (mem 36 1) (ex 37 (query h 36 37)))))
def values := conj (query H 33 41) (conj (query H 34 42) (query H 36 43))
def levels := conj values (conj (mem 41 42) (conj (mem 42 43) (mem 43 3)))
def solution := ex 41 (ex 42 (ex 43 levels))
def answer := ex 33 (ex 34 (ex 36 (conj StrictTail.chain solution)))
def full := all 30 (all 31 (imp (StrictTail.natural 30)
  (imp (succAt 30 31) (imp (succAt 31 0) answer))))
def result := ex H (conj (graph H) full)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def first : Tree (imp (succAt 1 6) (imp (LevelQuery.function 7)
    (all 36 (imp (mem 36 1) (ex 37 (query 7 36 37)))))) := by
  let Γ := [mem 36 1,LevelQuery.function 7,succAt 1 6]
  have u : Seq Γ (LevelQuery.function 7) := Seq.top.weak
  have s : Seq Γ (succAt 1 6) := Seq.top.weak.weak
  have w : Seq Γ (mem 36 1) := Seq.top
  have z : Seq Γ (iff (mem 36 6) (imp (neg (mem 36 1)) (eq 36 1))) :=
    s.inst 36 (by decide)
  have i := z.second.mp (Seq.intro (Seq.boom w.weak Seq.top))
  have t : Seq Γ (ex 37 (query 7 36 37)) := by
    apply Seq.obtainEx (u.spec.mp i) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 Seq.top.first
  exact (Seq.gen 36 t.intro (fresh (by decide))).intro.intro.proof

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
      (Seq.mp.liftTree (Alpha.sound 64 (OpenB.read (LTF.B.ArithGraph.univ (LTF.B.ArithGraph.univ
        (LTF.B.ArithGraph.arr (LTF.B.ArithGraph.entry (7 : Fin 10) 8 9)
          (LTF.B.EmbeddingFormula.rankRule 7 8 9))))) (Endpoint.rule 7) (by decide))).mp u.second.second.second
    exact Seq.witness 7 (Seq.pair r (Seq.pair q (((Seq.mp.liftTree first).mp u.first).mp m)))
  have k : Seq [domainStage] (ex H (graph H)) :=
    (Seq.mp.liftTree (Alpha.sound 64 (ex 7 (graph 7)) (ex H (graph H)) (by decide))).mp t
  exact k.intro.proof

private def increase : Tree (imp RankBridge.raw (imp (query H 33 41)
    (imp (query H 34 42) (imp (mem 33 34) (mem 41 42))))) := by
  let Γ := [mem 33 34,query H 34 42,query H 33 41,RankBridge.raw]
  have r : Seq Γ RankBridge.raw := Seq.top.weak.weak.weak
  have q : Seq Γ (query H 33 41) := Seq.top.weak.weak
  have j : Seq Γ (imp (query H 34 42) (RankPair.rule 34 42)) :=
    (r.inst 34 (by decide)).inst 42 (by decide)
  have y : Seq Γ (iff (mem 41 42) (RankPair.test 34 41)) :=
    (j.mp Seq.top.weak).inst 41 (by decide)
  have s : Seq Γ (sub 41 41) :=
    Seq.gen 16 (Seq.self _) (fresh (by decide))
  have v : Seq Γ (ex 13 (RankPair.earlier 34 41 33 13)) := by
    have w : Seq Γ (RankPair.earlier 34 41 33 41) := Seq.pair Seq.top (Seq.pair q s)
    let n := all 13 (neg (RankPair.earlier 34 41 33 13))
    have h : Seq (n::Γ) n := Seq.top
    exact Seq.deny w.weak (h.inst 41 (by decide))
  have z : Seq Γ (RankPair.test 34 41) := by
    let n := all 2 (neg (ex 13 (RankPair.earlier 34 41 2 13)))
    have h : Seq (n::Γ) n := Seq.top
    exact Seq.deny v.weak (h.inst 33 (by decide))
  exact (y.second.mp z).intro.intro.intro.intro.proof

private def step := Tree.generalize 33 (Tree.generalize 41
  (Tree.generalize 34 (Tree.generalize 42 increase)))

private def assemble : Tree (imp (graph H) (imp StrictTail.chain (imp values levels))) := by
  let Γ := [values,StrictTail.chain,graph H]
  have v : Seq Γ values := Seq.top
  have t : Seq Γ StrictTail.chain := Seq.top.weak
  have g : Seq Γ (graph H) := Seq.top.weak.weak
  have x := ((((Seq.mp.liftTree increase).mp g.first).mp v.first).mp
    v.second.first).mp t.second.first
  have b : Seq Γ (imp RankBridge.raw (imp (query H 34 42) (imp (query H 36 43)
      (imp (mem 34 36) (mem 42 43))))) := by
    have u : Seq Γ (all 33 (all 41 (all 34 (all 42 (imp RankBridge.raw
        (imp (query H 33 41) (imp (query H 34 42) (imp (mem 33 34) (mem 41 42))))))))) :=
      Seq.mp.liftTree step
    have w : Seq Γ (all 33 (all 41 (all 36 (all 43 (imp RankBridge.raw
        (imp (query H 33 41) (imp (query H 36 43) (imp (mem 33 36) (mem 41 43))))))))) :=
      Alpha.convert u (by decide)
    exact ((w.inst 34 (by decide)).inst 42 (by decide)).spec.spec
  have y := (((b.mp g.first).mp v.second.first).mp v.second.second).mp t.second.second
  have c : Seq Γ (imp RankBridge.raw (imp (query H 36 43) (imp (query H 1 3)
      (imp (mem 36 1) (mem 43 3))))) :=
    ((((Seq.mp.liftTree step).inst 36 (by decide)).inst 43 (by decide)).inst
      1 (by decide)).inst 3 (by decide)
  have z := (((c.mp g.first).mp v.second.second).mp g.second.first).mp t.first.second.second.first.second
  exact (Seq.pair v (Seq.pair x (Seq.pair y z))).intro.intro.intro.proof

private def choose : Tree (imp (graph H) (imp StrictTail.chain solution)) := by
  let Γ := [StrictTail.chain,graph H]
  have g : Seq Γ (graph H) := Seq.top.weak
  have t : Seq Γ StrictTail.chain := Seq.top
  have a : Seq Γ (imp (mem 33 1) (ex 37 (query H 33 37))) :=
    g.second.second.inst 33 (by decide)
  have b : Seq Γ (imp (mem 34 1) (ex 37 (query H 34 37))) :=
    g.second.second.inst 34 (by decide)
  have x : Seq Γ (ex 41 (query H 33 41)) := Alpha.convert (a.mp t.first.first.first.second) (by decide)
  have y : Seq Γ (ex 42 (query H 34 42)) := Alpha.convert (b.mp t.first.second.first.second) (by decide)
  have z : Seq Γ (ex 43 (query H 36 43)) :=
    Alpha.convert (g.second.second.spec.mp t.first.second.second.first.second) (by decide)
  have d : Seq Γ solution := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx z.weak.weak _ (fresh (by decide)) (by decide)
    have u := ((Seq.mp.liftTree assemble).mp g).mp t
    exact Seq.witness 41 (Seq.witness 42 (Seq.witness 43 (u.weak.weak.weak.mp
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)))))
  exact d.intro.intro.proof

private def transfer : Tree (imp (graph H) (imp StrictTail.result full)) := by
  let Γ := [succAt 31 0,succAt 30 31,StrictTail.natural 30,StrictTail.result,graph H]
  have g : Seq Γ (graph H) := Seq.top.weak.weak.weak.weak
  have s : Seq Γ StrictTail.result := Seq.top.weak.weak.weak
  have t := ((s.spec.spec.mp Seq.top.weak.weak).mp Seq.top.weak).mp Seq.top
  have a : Seq (StrictTail.chain::Γ) answer :=
    Seq.witness 33 (Seq.witness 34 (Seq.witness 36
      (Seq.pair Seq.top (((Seq.mp.liftTree choose).mp g.weak).mp Seq.top))))
  have z := (Height.unpack [33,34,36] a (by decide)).intro.mp t
  have y := Seq.gen 31 z.intro.intro.intro (fresh (by decide))
  exact (Seq.gen 30 y (fresh (by decide))).intro.intro.proof

def derive : Tree (imp domainStage (imp StrictTail.result result)) := by
  let Γ := [StrictTail.result,domainStage]
  have d : Seq Γ result := by
    apply Seq.obtainEx ((Seq.mp.liftTree hierarchy).mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    exact Seq.witness H (Seq.pair Seq.top (((Seq.mp.liftTree transfer).mp Seq.top).mp Seq.top.weak))
  exact d.intro.intro.proof

theorem derivePrf : LTF.B.Prf .zf (code derive)
    (toB (imp domainStage (imp StrictTail.result result))).code = true := checked derive
#check derivePrf
#print axioms derivePrf
end LTF.C.Hilbert.Nested
