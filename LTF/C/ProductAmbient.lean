import LTF.C.RankCut
import LTF.C.BoundedGraph

/-! A common ambient level for the right multiplication columns.
The hierarchy is the one used for the internal cuts. Its value at
the selected index receives name 30 and the source receives alias 41.
Pair closure at the selected index uses its separate limit test. -/
namespace LTF.C.Hilbert.ProductAmbient
open Formula OpenB
open RankRule (H)
open EntryCanon (query)

set_option maxRecDepth 8192

def ambient := conj (LevelQuery.cells 41)
  (conj (mem 30 41) (BoundedGraph.subsetClosed.change 31 41))
def aliasOfSource := ex 41 (conj (eq 41 3) ambient)
def atPoint := conj (query H 27 30) (conj aliasOfSource
  (imp (LimitPair.limit.change 30 27) (LevelQuery.cells 30)))
def each := all 27 (imp (mem 27 1) (ex 30 atPoint))
def hierarchy := conj (RankCut.graph H) RankCut.levels
def result := ex H (conj hierarchy each)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def ord := conj (Endpoint.trans 1) (LimitPair.limit.change 30 1)
private def closedSource := conj (LevelQuery.cells 3)
  (BoundedGraph.subsetClosed.change 31 3)
private def total (i : Nat) := all 36 (imp (mem 36 i) (ex 37 (query H 36 37)))
private def input (i v : Nat) := conj (Endpoint.rule H) (conj (query H i v)
  (conj (total i) (LimitPair.limit.change 30 i)))

def ordOfLow : Tree (imp low ord) := by
  have h : Seq [low] low := Seq.top
  have t : Seq [low] (Endpoint.trans 1) := Alpha.convert h.first.first (by decide)
  have d : Seq [low] (LimitPair.down.change 30 1) :=
    Alpha.convert h.first.second.first (by decide)
  have l : Seq [low] (LimitPair.linear.change 30 1) :=
    Alpha.convert h.first.second.second (by decide)
  have s : Seq [low] (LimitPair.step.change 30 1) :=
    Alpha.convert h.second.second (by decide)
  exact (Seq.pair t (Seq.pair d (Seq.pair l s))).intro.proof

private def closedAtSource : Tree (imp ord (imp (Nested.graph H) closedSource)) := by
  let Γ := [Nested.graph H,ord]
  have g : Seq Γ (Nested.graph H) := Seq.top
  have h : Seq Γ ord := Seq.top.weak
  let u := Tree.generalize 30 (Tree.generalize 31 LevelQuery.fromLimit)
  let v := Tree.generalize 30 (Tree.generalize 31 LevelSubset.derive)
  have a : Seq Γ (imp (input 1 3) (LevelQuery.cells 3)) :=
    ((Seq.mp.liftTree u).inst 1 (by decide)).inst 3 (by decide)
  have b : Seq Γ (imp (conj (Endpoint.rule H) (query H 1 3))
      (BoundedGraph.subsetClosed.change 31 3)) :=
    ((Seq.mp.liftTree v).inst 1 (by decide)).inst 3 (by decide)
  have k := a.mp (Seq.pair g.first
    (Seq.pair g.second.first (Seq.pair g.second.second h.second)))
  exact (Seq.pair k (b.mp (Seq.pair g.first g.second.first))).intro.intro.proof

private def nameSource : Tree (imp closedSource (imp (mem 30 3) aliasOfSource)) := by
  let Γ := [mem 30 3,closedSource]
  have h : Seq Γ closedSource := Seq.top.weak
  have e : Seq Γ (conj (eq 3 3) (ambient.change 41 3)) :=
    Seq.pair (Seq.ax (.refl 3)) (Seq.pair h.first (Seq.pair Seq.top h.second))
  let n := all 41 (neg (conj (eq 41 3) ambient))
  have b : Seq (n::Γ) n := Seq.top
  exact (Seq.deny e.weak (b.inst 3 (by decide))).intro.intro.proof

private def cellsAtPoint : Tree (imp ord (imp (Nested.graph H)
    (imp (mem 27 1) (imp (query H 27 30)
      (imp (LimitPair.limit.change 30 27) (LevelQuery.cells 30)))))) := by
  let Γ := [LimitPair.limit.change 30 27,query H 27 30,mem 27 1,Nested.graph H,ord]
  have g : Seq Γ (Nested.graph H) := Seq.top.weak.weak.weak
  have h : Seq Γ ord := Seq.top.weak.weak.weak.weak
  have z : Seq Γ (imp (mem 27 1) (all 41 (imp (mem 41 27) (mem 41 1)))) :=
    h.first.inst 27 (by decide)
  have w : Seq Γ (imp (mem 36 27) (mem 36 1)) :=
    (z.mp Seq.top.weak.weak).inst 36 (by decide)
  have t : Seq Γ (total 27) := Seq.gen 36
    (Seq.intro (g.second.second.spec.weak.mp (w.weak.mp Seq.top))) (fresh (by decide))
  let u := Tree.generalize 30 (Tree.generalize 31 LevelQuery.fromLimit)
  have a : Seq Γ (imp (input 27 30) (LevelQuery.cells 30)) :=
    ((Seq.mp.liftTree u).inst 27 (by decide)).inst 30 (by decide)
  have k := a.mp (Seq.pair g.first (Seq.pair Seq.top.weak (Seq.pair t Seq.top)))
  exact k.intro.intro.intro.intro.intro.proof

private def small : Tree (imp RankCut.levels (all 51 (all 54
    (imp RankCut.point (mem 54 3))))) := by
  have h : Seq [RankCut.levels] RankCut.levels := Seq.top
  have e := Seq.gen 54 (Seq.intro (h.spec.spec.weak.mp Seq.top).first)
    (fresh (by decide +kernel))
  exact (Seq.gen 51 e (fresh (by decide +kernel))).intro.proof

def extend : Tree (imp ord (imp hierarchy each)) := by
  let Γ := [mem 27 1,hierarchy,ord]
  have g : Seq Γ hierarchy := Seq.top.weak
  have h : Seq Γ ord := Seq.top.weak.weak
  have p : Seq Γ (mem 27 1) := Seq.top
  have b : Seq Γ (imp (conj (mem 27 1) (query H 27 30)) (mem 30 3)) :=
    (((Seq.mp.liftTree small).mp g.second).inst 27 (by decide)).inst 30 (by decide)
  have a : Seq Γ (imp (mem 27 1) (ex 37 (query H 27 37))) :=
    g.first.first.second.second.inst 27 (by decide)
  have m : Seq Γ (ex 30 (query H 27 30)) := Alpha.convert (a.mp p) (by decide)
  have c := ((Seq.mp.liftTree closedAtSource).mp h).mp g.first.first
  have k := (((Seq.mp.liftTree cellsAtPoint).mp h).mp g.first.first).mp p
  have e : Seq Γ (ex 30 atPoint) := by
    apply Seq.obtainEx m _ (fresh (by decide +kernel)) (by decide +kernel)
    have z : Seq (query H 27 30::Γ) (query H 27 30) := Seq.top
    have t := b.weak.mp (Seq.pair p.weak z)
    have y := ((Seq.mp.liftTree nameSource).mp c.weak).mp t
    exact Seq.witness 30 (Seq.pair z (Seq.pair y (k.weak.mp z)))
  exact (Seq.gen 27 e.intro (fresh (by decide +kernel))).intro.intro.proof

def derive : Tree (imp (conj low domainStage) result) := by
  let p := conj low domainStage
  have h : Seq [p] p := Seq.top
  have s := (Seq.mp.liftTree ordOfLow).mp h.first
  have a := (Seq.mp.liftTree RankCut.derive).mp h
  have d : Seq [p] result := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    have g : Seq [hierarchy,p] hierarchy := Seq.top
    have r := ((Seq.mp.liftTree extend).mp s.weak).mp g
    exact Seq.witness H (Seq.pair g r)
  exact d.intro.proof

def tape : Checked (imp (conj low domainStage) result) := compile derive

#check tape
#print axioms tape
end LTF.C.Hilbert.ProductAmbient
