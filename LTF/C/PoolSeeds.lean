import LTF.C.CriticalColumns
import LTF.C.PoolHeights

/-! The two seeds in the actual pool. At the critical point the
value of graph 5 is the last point of the original sequence. This
provides its height test. The exact identity is admitted even when
it has no value at that point. -/
namespace LTF.C.Hilbert.PoolSeeds
open Formula OpenB
open Height (D gamma pool)
open Descent (edge A)
open EntryCanon (query)
open PoolHeights (height bounded hasValue idAt plain admission)
open TraceIdentity (exactGraph)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def source := conj (Endpoint.trans 3) (conj AppliedCut.ordinals (Coordinate.total 5 3))
def heights := conj (mem gamma A) (mem 36 A)
def named := conj (eq A 1) heights
def initial := conj source (conj C2.matrix RankColumns.selected)

def collect : Seq context source := by
  have f := InternalCut.collect.first.second.second.second
  have u : Seq context elementary := Seq.top.weak.weak.weak.weak.weak.weak
  have m := (Seq.mp.liftTree AtomicClause.derive).mp u
  exact Seq.pair f.first (Seq.pair f.second.second.second.second.first.first m.first.first.second)

def name : Tree (imp C2.matrix (ex A named)) := by
  have h : Seq [C2.matrix] C2.matrix := Seq.top
  have g := (Seq.mp.liftTree CriticalColumns.inSource).mp h
  have v : Seq [C2.matrix] (mem 36 1) := h.first.first.second.second.first.second
  have s : Seq [C2.matrix] (named.change A 1) :=
    Seq.pair (Seq.ax (.refl 1)) (Seq.pair g v)
  have b : Seq [all A (neg named),C2.matrix] (all A (neg named)) := Seq.top
  have d : Seq [C2.matrix] (ex A named) := Seq.deny s.weak (b.inst 1 (by decide))
  exact d.intro.proof

private def identity : Tree (imp (mem gamma A)
    (all 47 (imp (exactGraph 47) (conj (height 47) (eq 47 47))))) := by
  let Γ := [exactGraph 47,mem gamma A]
  have h : Seq Γ (exactGraph 47) := Seq.top
  have t : Seq Γ (iff (edge 47 gamma 2) (conj (mem gamma D) (eq 2 gamma))) :=
    (h.second.inst gamma (by decide)).inst 2 (by decide)
  have b : Seq Γ (bounded 47) := by
    apply Seq.gen 2 _ (fr (by decide))
    apply Seq.intro
    have e := (t.first.weak.mp Seq.top).second
    have n := (Seq.ax (.eqChange 2 gamma (neg (mem 2 A)) (by decide))).mp e
    exact ((Seq.ax (.classic (mem gamma A) (mem 2 A))).mp n).mp Seq.top.weak.weak
  have a : Seq Γ (imp (TraceIdentity.idLaw 47) (idAt 47)) :=
    (Seq.mp.liftTree (Tree.generalize Height.F TraceIdentity.map)).inst 47 (by decide)
  have u : Seq Γ (height 47) :=
    Seq.pair b (Seq.intro (Seq.boom (a.mp h.second).weak Seq.top))
  have v := Seq.pair u (Seq.ax (.refl 47))
  exact (Seq.gen 47 v.intro (fr (by decide))).intro.proof

private def edgeTest : Tree (iff (query 5 gamma 2) (edge 5 gamma 2)) := by
  let e := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have s : Seq [] (iff (query 5 gamma 2) (edge 5 gamma 2)) :=
    (((Seq.mp.liftTree e).inst 5 (by decide)).inst gamma (by decide)).inst 2 (by decide)
  exact s.proof

def pointImage : Tree (imp C2.matrix (query 5 gamma 36)) := by
  have h : Seq [C2.matrix] C2.matrix := Seq.top
  have e : Seq [C2.matrix] (eq 34 gamma) := h.second.first.second
  have q : Seq [C2.matrix] (query 5 34 36) := h.first.first.second.second.second
  have v : Seq [C2.matrix] (query 5 gamma 36) := eqMove e q (by decide)
  exact v.intro.proof

private def original : Tree (imp source (imp C2.matrix (imp (mem 36 A) (height 5)))) := by
  let Γ := [mem 36 A,C2.matrix,source]
  have m : Seq Γ C2.matrix := Seq.top.weak
  have h : Seq Γ source := Seq.top.weak.weak
  have s : Seq Γ (imp (Coordinate.total 5 3) (Coordinate.single 5 3)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 5 (by decide)).inst 3 (by decide)
  have q := (Seq.mp.liftTree pointImage).mp m
  have k := (Seq.mp.liftTree CriticalColumns.inSource).mp m
  have d : Seq Γ (mem gamma 3) := (h.second.first.inst gamma (by decide)).mp k
  have u : Seq Γ (Coordinate.singleAt 5 gamma) :=
    ((s.mp h.second.second).inst gamma (by decide)).mp d
  have y : Seq Γ (imp (query 5 gamma 2) (eq 36 2)) :=
    ((u.inst 36 (by decide)).inst 2 (by decide)).mp q
  have b : Seq Γ (bounded 5) := by
    apply Seq.gen 2 _ (fr (by decide +kernel))
    apply Seq.intro
    have e := y.weak.mp ((Seq.mp.liftTree edgeTest).second.mp Seq.top)
    have w : Seq Γ (mem 36 A) := Seq.top
    exact eqMove e w.weak rfl
  have z : Seq Γ (iff (query 5 gamma 36) (edge 5 gamma 36)) :=
    (Seq.mp.liftTree (Tree.generalize 2 edgeTest)).inst 36 (by decide)
  have n : Seq (all 2 (neg (edge 5 gamma 2))::Γ)
      (all 2 (neg (edge 5 gamma 2))) := Seq.top
  have w : Seq Γ (hasValue 5) := Seq.deny (z.first.mp q).weak (n.inst 36 (by decide))
  have t : Seq Γ (height 5) := Seq.pair b (Seq.intro w.weak)
  exact t.intro.intro.intro.proof

def admitSeeds : Tree (imp source (imp C2.matrix (imp heights (admission plain)))) := by
  let Γ := [heights,C2.matrix,source]
  have h : Seq Γ heights := Seq.top
  have i := (Seq.mp.liftTree identity).mp h.first
  have b := (((Seq.mp.liftTree original).mp Seq.top.weak.weak).mp Seq.top.weak).mp h.second
  have v : Seq Γ (admission plain) := Seq.pair i (Seq.pair b (Seq.ax (.refl 5)))
  exact v.intro.intro.intro.proof

private def restrictTotal : Tree (imp source (imp (mem D 3) (Coordinate.total 5 D))) := by
  let Γ := [mem D 3,source]
  have h : Seq Γ source := Seq.top.weak
  have a : Seq Γ (imp (mem D 3) (all 41 (imp (mem 41 D) (mem 41 3)))) :=
    h.first.inst D (by decide)
  have d : Seq Γ (imp (mem 36 D) (mem 36 3)) :=
    (a.mp Seq.top).inst 36 (by decide)
  have v : Seq Γ (Coordinate.total 5 D) :=
    Seq.gen 36 (Seq.intro (h.second.second.spec.weak.mp (d.weak.mp Seq.top)))
      (fr (by decide +kernel))
  exact v.intro.intro.proof

def total : Tree (imp initial PoolSeparation.input) := by
  have h : Seq [initial] initial := Seq.top
  have s := h.second.second.second
  have v := ((Seq.mp.liftTree restrictTotal).mp h.first).mp s.first
  exact (Seq.pair s.second.first v).intro.proof

def tape : Checked (imp source (imp C2.matrix (imp heights (admission plain)))) :=
  compile admitSeeds
#check tape
#print axioms tape
#check total
#print axioms total
end LTF.C.Hilbert.PoolSeeds
