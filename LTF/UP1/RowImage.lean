import LTF.UP1.Graph

/-! P06. Left translation by the generator on the actual orbit. -/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g elt mul)
open LTF.U1 LTF.U1.Arithmetic

namespace RowImage

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def row (x : Nat) := Graph.specification (mul x) 112

def make : Tree (ex 112 (row g)) :=
  Graph.existsGraph (mul g) (by constructor <;> first | rfl | decide)

private def assumes (x : Nat) := conj (row x) (conj (onOrbit x)
  (conj OrbitClosure.typed (conj OrbitClosure.closed Stage.total)))
private def value := conj (elt 43) (conj (mul 114 100 43)
  (all 44 (imp (mul 114 100 44) (eq 43 44))))
private def answer := conj (onOrbit 101) (conj (edge 112 100 101)
  (all 102 (imp (edge 112 100 102) (eq 101 102))))

private def single : Rule (assumes 114) (singleAt 112) := by
  let Γ := [onOrbit 100,assumes 114]
  have h : Seq Γ (assumes 114) := Seq.top.weak
  have r := h.first
  have x := h.second.first
  have y : Seq Γ (onOrbit 100) := Seq.top
  have a := h.second.second
  have tx : Seq Γ (imp (onOrbit 114) (elt 114)) := a.first.inst 114 (by decide)
  have ty : Seq Γ (imp (onOrbit 100) (elt 100)) := a.first.inst 100 (by decide)
  have t : Seq Γ (imp (conj (elt 114) (elt 100)) (ex 43 value)) :=
    (a.second.second.inst 114 (by decide)).inst 100 (by decide)
  have c : Seq Γ (imp (onOrbit 114) (imp (onOrbit 100)
      (imp (mul 114 100 43) (onOrbit 43)))) :=
    ((a.second.first.inst 114 (by decide)).inst 100 (by decide)).spec
  have e : Seq Γ (iff (edge 112 100 43) (Graph.cell (mul 114) 100 43)) :=
    r.spec.inst 43 (by decide)
  have u : Seq Γ (ex 101 answer) := by
    apply Seq.obtainEx (t.mp (Seq.pair (tx.mp x) (ty.mp y))) _ (fresh (by decide)) (by decide)
    let Δ := value::Γ
    have v : Seq Δ value := Seq.top
    have k := ((c.mp x).mp y).weak.mp v.second.first
    have w := e.second.weak.mp (Seq.pair (ty.mp y).weak (Seq.pair v.first v.second.first))
    have m : Seq Δ (all 102 (imp (edge 112 100 102) (eq 43 102))) := by
      have d : Seq Δ (imp (mul 114 100 102) (eq 43 102)) :=
        v.second.second.inst 102 (by decide)
      apply Seq.gen 102 _ (fresh (by decide))
      apply Seq.intro
      exact d.weak.mp (r.spec.spec.first.weak.weak.mp Seq.top).second.second
    apply Seq.deny (Seq.pair k (Seq.pair w m)).weak
    have n : Seq (all 101 (neg answer)::Δ) (all 101 (neg answer)) := Seq.top
    exact n.inst 43 (by decide)
  exact (Seq.gen 100 u.intro (fresh (by decide))).intro.proof

private def source := conj (onOrbit 100) (conj (onOrbit 101) (mul 100 101 102))
private def target := conj (edge 112 100 103) (conj (edge 112 101 104) (edge 112 102 105))
private def law := conj (row 114) (conj (elt 114) Stage.ld)

private def morphism : Rule law (preserve 112) := by
  let Γ := [target,source,law]
  have h : Seq Γ law := Seq.top.weak.weak
  have t : Seq Γ target := Seq.top
  have a : Seq Γ source := Seq.top.weak
  have u : Seq Γ (iff (edge 112 100 103) (Graph.cell (mul 114) 100 103)) :=
    h.first.spec.inst 103 (by decide)
  have v : Seq Γ (iff (edge 112 101 104) (Graph.cell (mul 114) 101 104)) :=
    (h.first.inst 101 (by decide)).inst 104 (by decide)
  have w : Seq Γ (iff (edge 112 102 105) (Graph.cell (mul 114) 102 105)) := by
    have h₀ : Seq [law] law := Seq.top
    have h' : Seq [law] (all 100 (iff (edge 112 100 105) (Graph.cell (mul 114) 100 105))) :=
      Seq.gen 100 (h₀.first.spec.inst 105 (by decide)) (fresh (by decide))
    exact h'.weak.weak.inst 102 (by decide)
  have x := u.first.mp t.first
  have y := v.first.mp t.second.first
  have z := w.first.mp t.second.second
  let triangle := conj (mul 114 100 103) (conj (mul 114 101 104) (mul 100 101 102))
  let args := conj (elt 114) (conj (elt 100) (elt 101))
  have ld : Seq Γ (imp args (all 44 (all 45 (all 46 (imp
      (conj (mul 114 100 44) (conj (mul 114 101 45) (mul 100 101 46)))
      (all 47 (imp (mul 114 46 47) (mul 44 45 47)))))))) :=
    ((h.second.second.inst 114 (by decide)).inst 100 (by decide)).inst 101 (by decide)
  have m := ld.mp (Seq.pair h.second.first (Seq.pair x.first y.first))
  have n : Seq Γ (imp triangle (all 47 (imp (mul 114 102 47) (mul 103 104 47)))) :=
    ((m.inst 103 (by decide)).inst 104 (by decide)).inst 102 (by decide)
  have k := n.mp (Seq.pair x.second.second (Seq.pair y.second.second a.second.second))
  have d : Seq Γ (imp (mul 114 102 105) (mul 103 104 105)) := k.inst 105 (by decide)
  have p : Seq [law] (preserve 112) := by
    apply Seq.gen 100 _ (fresh (by decide))
    apply Seq.gen 101 _ (fresh (by decide))
    apply Seq.gen 102 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 103 _ (fresh (by decide))
    apply Seq.gen 104 _ (fresh (by decide))
    apply Seq.gen 105 _ (fresh (by decide))
    exact (d.mp z.second.second).intro
  exact p.intro.proof

/-- This construction also works with any later left factor on the orbit. -/
def translate : Rule Reduction.data (imp (onOrbit 114) (imp (row 114) (endo 112))) := by
  let Γ := [row 114,onOrbit 114,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak.weak
  have x : Seq Γ (onOrbit 114) := Seq.top.weak
  have r : Seq Γ (row 114) := Seq.top
  have c := h.second.first
  have t := (Seq.mp.liftTree OrbitClosure.range).mp h
  have k := (Seq.mp.liftTree OrbitClosure.derive).mp h
  have m : Seq Γ (imp (onOrbit 114) (elt 114)) := t.inst 114 (by decide)
  have b : Seq Γ (imp (elt 114) (conj (mul I 114 114) (mul 114 I I))) :=
    c.second.second.first.inst 114 (by decide)
  have a : Seq Γ (iff (edge 112 I I) (Graph.cell (mul 114) I I)) :=
    (r.inst I (by decide)).inst I (by decide)
  have i := a.second.mp (Seq.pair c.first.first (Seq.pair c.first.first (b.mp (m.mp x)).second))
  have p : Seq Γ (assumes 114) := Seq.pair r
    (Seq.pair x (Seq.pair t (Seq.pair k c.second.first)))
  have s := (Seq.mp.liftTree single).mp p
  have f := (Seq.mp.liftTree morphism).mp
    (Seq.pair r (Seq.pair (m.mp x) c.second.second.second))
  exact (Seq.pair s (Seq.pair i f)).intro.intro.intro.proof

private def graphData := conj (elt I) LeftGraph.typed

private def typeAtPeriod : Rule graphData (imp (left 71 152) (elt 152)) := by
  let Γ := [neg (elt 152),left 71 152,graphData]
  have h : Seq Γ graphData := Seq.top.weak.weak
  have n : Seq Γ (neg (elt 152)) := Seq.top
  have l : Seq Γ (left 71 152) := Seq.top.weak
  have u : Seq Γ (neg (conj (vacuous 71) (eq 152 I))) := by
    apply Seq.deny h.first.weak
    have f : Seq (conj (vacuous 71) (eq 152 I)::Γ) (conj (vacuous 71) (eq 152 I)) :=
      Seq.top
    exact eqMove f.second n.weak rfl
  have t : Seq Γ (imp (edge Orbit.Q 150 152) (elt 152)) :=
    (h.second.inst 150 (by decide)).inst 152 (by decide)
  have e : Seq Γ (elt 152) := Seq.obtainEx (l.mp u) (t.weak.mp Seq.top.second)
    (fresh (by decide)) (by decide)
  exact (Seq.raa e n).intro.intro.proof

private def imageAt : Rule (conj (row g) graphData)
    (imp (rowHit 71) (mapped 112 71)) := by
  let a := conj (row g) graphData
  let Γ := [rowHit 71,a]
  have h : Seq Γ a := Seq.top.weak
  have t := (Seq.mp.liftTree typeAtPeriod).mp h.second
  have w : Seq Γ (iff (edge 112 152 I) (Graph.cell (mul g) 152 I)) :=
    (h.first.inst 152 (by decide)).inst I (by decide)
  have r : Seq Γ (mapped 112 71) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let q := conj (left 71 152) (mul g 152 I)
    have v : Seq (q::Γ) q := Seq.top
    have e := w.second.weak.mp
      (Seq.pair (t.weak.mp v.first) (Seq.pair h.second.first.weak v.second))
    exact Seq.witness 152 (Seq.pair v.first e)
  exact r.intro.intro.proof

private def before : Rule (row g) (imp (mapped 112 151) (rowHit 151)) := by
  let Γ := [mapped 112 151,row g]
  have h : Seq Γ (row g) := Seq.top.weak
  have w : Seq Γ (iff (edge 112 152 I) (Graph.cell (mul g) 152 I)) :=
    (h.inst 152 (by decide)).inst I (by decide)
  have r : Seq Γ (rowHit 151) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let q := conj (left 151 152) (edge 112 152 I)
    have v : Seq (q::Γ) q := Seq.top
    exact Seq.witness 152 (Seq.pair v.first (w.first.weak.mp v.second).second.second)
  exact r.intro.intro.proof

private def imageLength : Rule (conj (row g) graphData)
    (imp period (lengthAt (mapped 112) 71)) := by
  let b := conj (row g) graphData
  let Γ := [period,b]
  have h : Seq Γ b := Seq.top.weak
  have p : Seq Γ period := Seq.top
  have v := ((Seq.mp.liftTree imageAt).mp h).mp p.second.second.first
  have s := (Seq.mp.liftTree before).mp h.first
  have m : Seq Γ (all 151 (imp (mem 151 71) (imp (pos 151) (neg (mapped 112 151))))) := by
    apply Seq.gen 151 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.deny (s.weak.weak.weak.mp Seq.top)
      (((p.second.second.second.spec.weak.mp Seq.top).weak.mp Seq.top).weak)
  exact (Seq.pair p.first (Seq.pair p.second.first (Seq.pair v m))).intro.intro.proof

def firstImage : Rule (conj Reduction.data period) (imp (row g) (image 112 71)) := by
  let Γ := [row g,conj Reduction.data period]
  have r : Seq Γ (row g) := Seq.top
  have h : Seq Γ (conj Reduction.data period) := Seq.top.weak
  have d := h.first
  have a : Seq Γ (imp Reduction.data (imp (onOrbit g) (imp (row g) (endo 112)))) :=
    (Seq.mp.liftTree (Tree.generalize 114 translate)).inst g (by decide)
  have t := ((a.mp d).mp ((Seq.mp.liftTree OrbitClosure.generator).mp d)).mp r
  have q := ((Seq.mp.liftTree LeftGraph.derive).mp d).second.first
  have l := ((Seq.mp.liftTree imageLength).mp
    (Seq.pair r (Seq.pair d.second.first.first.first q))).mp h.second
  exact (Seq.pair t l).intro.intro.proof

def dominates (k : Nat) := imp (succAt 115 116) (imp (mem 115 k) (le 116 k))

private def zero : Tree (Induction.base (dominates 0)) := by
  let Γ := [mem 115 4,succAt 115 116,vacuous 4]
  have h : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have a : Seq Γ (neg (mem 115 4)) := h.inst 115 (by decide)
  have b : Seq Γ (le 116 4) := Seq.boom Seq.top a
  exact Tree.generalize 4 b.intro.intro.intro.proof

private def step : Tree (Induction.step (dominates 0)) := by
  let Γ := [neg (mem 116 5),mem 115 5,succAt 115 116,succAt 4 5,dominates 4]
  have s : Seq Γ (succAt 4 5) := Seq.top.weak.weak.weak
  have h : Seq Γ (dominates 4) := Seq.top.weak.weak.weak.weak
  have n : Seq Γ (neg (mem 116 5)) := Seq.top
  have x : Seq Γ (succAt 115 116) := Seq.top.weak.weak
  have m : Seq Γ (iff (mem 115 5) (imp (neg (mem 115 4)) (eq 115 4))) :=
    s.inst 115 (by decide)
  have y : Seq Γ (iff (mem 116 5) (le 116 4)) := s.inst 116 (by decide)
  have a : Seq Γ (neg (mem 115 4)) :=
    Seq.deny (y.second.weak.mp ((h.mp x).weak.mp Seq.top)) n.weak
  have e := (m.first.mp (Seq.top.weak : Seq Γ (mem 115 5))).mp a
  have b : Seq Γ (succAt 4 116) := eqMove e x (by decide)
  have u : Seq Γ (imp (succAt 4 116) (imp (succAt 4 5) (eq 116 5))) :=
    (Seq.mp.liftTree (Tree.generalize 8 succUnique)).inst 116 (by decide)
  have d := (u.mp b).mp s
  have w := Seq.gen 5 d.intro.intro.intro.intro (fresh (by decide))
  exact Tree.generalize 4 w.intro.proof

/-- A membership bound for the predecessor gives a weak bound for
the successor, including the case where it is the endpoint itself. -/
def successorBound : Tree (imp Statement.inductiveAtZero (dominates 0)) :=
  Tree.specSelf (Tree.mp (Tree.mp (Induction.unrestricted (dominates 0)
    ⟨by decide,by decide,by decide,by decide⟩) zero) step)

def liveAt : Rule (conj RightPower.through (le 116 0)) (RightPower.live 116) := by
  let a := conj RightPower.through (le 116 0)
  let Γ := [neg (RightPower.live 116),a]
  have h : Seq Γ a := Seq.top.weak
  have n : Seq Γ (neg (RightPower.live 116)) := Seq.top
  have e : Seq Γ (imp (mem 116 0) (RightPower.live 116)) :=
    h.first.second.second.inst 116 (by decide)
  have u := h.second.mp (Seq.deny (e.weak.mp Seq.top) n.weak)
  have b : Seq Γ (neg (RightPower.live 0)) := eqMove u n (by decide)
  exact (Seq.raa h.first.first b).intro.proof

private def gate := conj (vacuous 115) (conj (mem 115 0) (succAt 115 116))

private def advance : Rule (conj Reduction.data gate) (RightPower.live 116) := by
  let a := conj Reduction.data gate
  have h : Seq [a] a := Seq.top
  have s := (Seq.mp.liftTree successorBound).mp h.first.first
  have v := (s.mp h.second.second.second).mp h.second.second.first
  have k := (Seq.mp.liftTree RightPower.prefixProof).mp h.first
  exact ((Seq.mp.liftTree liveAt).mp (Seq.pair k v)).intro.proof

private def start : Rule (conj Reduction.data gate) (edge Right.P 115 g) := by
  let a := conj Reduction.data gate
  have h : Seq [a] a := Seq.top
  have s : Seq [a] (imp (mem 115 0) (RightPower.live 115)) :=
    ((Seq.mp.liftTree RightPower.prefixProof).mp h.first).second.second.inst 115 (by decide)
  have o := h.first.second.second.second.first.first.second.second
  have k : Seq [a] (imp (vacuous 115)
      (conj (edge Orbit.Q 115 g) (conj (all 15 (imp (edge Orbit.Q 115 15) (eq 15 g)))
        (all 15 (imp (edge Right.P 115 15) (eq 15 g)))))) := o.inst 115 (by decide)
  have t : Seq [a] (imp (edge Right.P 115 13) (eq 13 g)) :=
    (k.mp h.second.first).second.second.inst 13 (by decide)
  have d : Seq [a] (edge Right.P 115 g) := by
    apply Seq.obtainEx (s.mp h.second.second.first) _ (fresh (by decide)) (by decide)
    let b := conj (edge Right.P 115 13) (conj (elt 13) (neg (eq 13 I)))
    have v : Seq [b,a] b := Seq.top
    exact eqMove (t.weak.mp v.first) v.first (by decide)
  exact d.intro.proof

private def nextEntry : Rule (conj Reduction.data gate)
    (imp (edge Right.P 116 13) (mul g g 13)) := by
  let a := conj Reduction.data gate
  have h : Seq [a] a := Seq.top
  have t := (Seq.mp.liftTree RightPower.squareStep).mp h.first
  have b := (Seq.mp.liftTree start).mp h
  let n := Statement.inductiveAtZero.change 0 115
  have z : Seq [a] (imp (vacuous 115) n) :=
    (Seq.mp.liftTree Induction.natBase).inst 115 (by decide)
  let r := all 13 (all 16 (imp (edge Right.P 115 13)
    (imp (edge Right.P 116 16) (RightPower.adjacent 13 16))))
  have u : Seq [a] (imp (succAt 115 116) r) :=
    ((t.inst 115 (by decide)).mp (z.mp h.second.first)).inst 116 (by decide)
  have d : Seq [a] (imp (edge Right.P 115 g)
      (imp (edge Right.P 116 13) (RightPower.adjacent g 13))) :=
    ((u.mp h.second.second.second).inst g (by decide)).inst 13 (by decide)
  have p : Seq [edge Right.P 116 13,a] (mul g g 13) := ((d.mp b).weak.mp Seq.top).first
  exact p.intro.intro.proof

private def witnessBody (x : Nat) := conj (edge Right.P 116 x)
  (conj (edge 112 g x) (neg (eq x I)))

private def actual : Rule (conj Reduction.data gate)
    (imp (row g) (ex 114 (witnessBody 114))) := by
  let a := conj Reduction.data gate
  let Γ := [row g,a]
  have h : Seq Γ a := Seq.top.weak
  have f : Seq Γ (row g) := Seq.top
  have n := (Seq.mp.liftTree nextEntry).mp h
  have l := (Seq.mp.liftTree advance).mp h
  have t : Seq Γ (iff (edge 112 g 13) (Graph.cell (mul g) g 13)) :=
    (f.inst g (by decide)).inst 13 (by decide)
  have r : Seq Γ (ex 114 (witnessBody 114)) := by
    apply Seq.obtainEx l _ (fresh (by decide)) (by decide)
    let b := conj (edge Right.P 116 13) (conj (elt 13) (neg (eq 13 I)))
    let Δ := b::Γ
    have w : Seq Δ b := Seq.top
    have k := t.second.weak.mp (Seq.pair h.first.second.first.first.second.weak
      (Seq.pair w.second.first (n.weak.mp w.first)))
    have m : Seq Δ (witnessBody 13) := Seq.pair w.first (Seq.pair k w.second.second)
    apply Seq.deny m.weak
    let o := all 114 (neg (witnessBody 114))
    have e : Seq (o::Δ) o := Seq.top
    exact e.inst 13 (by decide)
  exact r.intro.intro.proof

def derive : Rule (conj Reduction.data period) (all 115 firstRow) := by
  let a := conj Reduction.data period
  let Γ := [gate,a]
  have h : Seq Γ a := Seq.top.weak
  have b := (Seq.mp.liftTree firstImage).mp h
  have u := (Seq.mp.liftTree actual).mp (Seq.pair h.first (Seq.top : Seq Γ gate))
  have r : Seq Γ (ex 112 (liveImage 116 112 71)) := by
    apply Seq.obtainEx (Seq.mp.liftTree make) _ (fresh (by decide)) (by decide)
    exact Seq.witness 112 (Seq.pair (b.weak.mp Seq.top) (u.weak.mp Seq.top))
  have d := Seq.gen 116 r.intro (fresh (by decide))
  exact (Seq.gen 115 d (fresh (by decide))).intro.proof

end RowImage

def rowImage : Rule families (all 115 firstRow) := by
  have h : Seq [families] families := Seq.top
  have c := h.first
  have d := Seq.pair c.first.first.first c.second.second.first
  exact ((Seq.mp.liftTree RowImage.derive).mp d).intro.proof

#check rowImage
#print axioms rowImage
end LTF.UP1
