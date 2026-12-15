import LTF.UG2.Separate
import LTF.C.Tuple

/-! G18. Form a relation from the (internal) set of indices 6 to the
stage 50. A union of a doubleton bounds both coordinates. Retain
support, range, and the exact graph reading for assignment changes. -/
namespace LTF.UG2.Assignment
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open Relation (fresh)
set_option maxRecDepth 8192

def maps (s v : Nat) := Tuple.maps s 6 v
def off (i s t : Nat) := all 200 (all 201 (imp
  (conj (neg (eq 200 i)) (query s 200 201)) (query t 200 201)))

private def pair := Restriction.unordered 203 6 50 204
private def union := all 205 (iff (mem 205 60) (ex 206 (conj (mem 206 203) (mem 205 206))))
private def cap := conj (all 110 (imp (mem 110 6) (mem 110 60)))
  (all 112 (imp (mem 112 50) (mem 112 60)))

private def outer : Rule (conj pair union) cap := by
  let p := conj pair union
  have h : Seq [p] p := Seq.top
  have i : Seq [p] (iff (mem 6 203) (imp (neg (eq 6 6)) (eq 6 50))) :=
    h.first.inst 6 (by decide +kernel)
  have j : Seq [p] (iff (mem 50 203) (imp (neg (eq 50 6)) (eq 50 50))) :=
    h.first.inst 50 (by decide +kernel)
  have x := i.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 6)) Seq.top))
  have y := j.second.mp (Seq.intro (Seq.ax (.refl 50)))
  have a : Seq [p] (iff (mem 110 60) (ex 206 (conj (mem 206 203) (mem 110 206)))) :=
    h.second.inst 110 (by decide +kernel)
  have b : Seq [p] (iff (mem 112 60) (ex 206 (conj (mem 206 203) (mem 112 206)))) :=
    h.second.inst 112 (by decide +kernel)
  have l : Seq [mem 110 6,p] (ex 6 (conj (mem 6 203) (mem 110 6))) :=
    Seq.witness 6 (Seq.pair x.weak Seq.top)
  have r : Seq [mem 112 50,p] (ex 50 (conj (mem 50 203) (mem 112 50))) :=
    Seq.witness 50 (Seq.pair y.weak Seq.top)
  have s := Seq.gen 110 (a.second.weak.mp (Alpha.convert l (by decide +kernel))).intro (fresh (by decide +kernel))
  have t := Seq.gen 112 (b.second.weak.mp (Alpha.convert r (by decide +kernel))).intro (fresh (by decide +kernel))
  exact (Seq.pair s t).intro.proof

private def bothBounds : Tree (ex 60 cap) := by
  have a : Seq [] (ex 203 pair) :=
    Alpha.convert (((Seq.ax .pair).inst 6 (by decide +kernel)).inst 50 (by decide +kernel)) (by decide +kernel)
  have b : Seq [pair] (ex 60 union) :=
    Alpha.convert ((Seq.ax .union).inst 203 (by decide +kernel)) (by decide +kernel)
  have x : Seq [union,pair] cap := (Seq.mp.liftTree outer).mp (Seq.pair Seq.top.weak Seq.top)
  have d := Seq.obtainEx b (Seq.witness 60 x) (fresh (by decide +kernel)) (by decide +kernel)
  exact (Seq.obtainEx a d (fresh (by decide +kernel)) (by decide +kernel)).proof

def clean (s : Nat) := all 36 (imp (mem 36 s)
  (ex 37 (ex 38 (conj (mem 37 6) (Ordered.op 36 37 38)))))
def rangeOn (s : Nat) := all 36 (all 37 (imp (query s 36 37) (mem 37 50)))

variable (f : Nat → Nat → Formula)

def rel (x y : Nat) := conj (mem x 6) (conj (mem y 50) (f x y))
def read := all 110 (all 112 (iff (query 23 110 112) (rel f 110 112)))
def data := conj (conj (clean 23) (rangeOn 23)) (read f)

private def bounded : Rule cap (Relation.bounded (rel f)) := by
  let p := rel f 110 112
  have c : Seq [p,cap] cap := Seq.top.weak
  have a : Seq [p,cap] p := Seq.top
  have t := Seq.pair (c.first.spec.mp a.first) (c.second.spec.mp a.second.first)
  exact (Seq.gen 110 (Seq.gen 112 t.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def support : Rule (Relation.supported (rel f)) (clean 23) := by
  let b := Relation.body (rel f) 16 114 115
  have h : Seq [b] b := Seq.top
  have u := (Seq.pair h.second.first h.first).intro.proof
  have c := underAll 16 (underImp (mem 16 23) (Stage.liftEx 114 (Stage.liftEx 115 u)))
  have x : Seq [Relation.supported (rel f)] (clean 23) :=
    Alpha.convert ((Seq.mp.liftTree c).mp Seq.top) (by decide +kernel)
  exact x.intro.proof

private def exactRead : Rule (Relation.exactGraph (rel f)) (read f) := by
  let q := iff (Descent.edge 23 110 112) (rel f 110 112)
  have a : Seq [q] q := Seq.top
  have b : Seq [q] (iff (query 23 110 112) (Descent.edge 23 110 112)) :=
    Seq.mp.liftTree Relation.canon
  have x := Seq.pair (Seq.intro (a.first.weak.mp (b.first.weak.mp Seq.top)))
    (Seq.intro (b.second.weak.mp (a.second.weak.mp Seq.top)))
  exact underAll 110 (underAll 112 x.intro.proof)

private def range : Rule (read f) (rangeOn 23) := by
  let p := iff (query 23 110 112) (rel f 110 112)
  have a : Seq [p] p := Seq.top
  have b := underAll 110 (underAll 112
    (Seq.intro (a.first.weak.mp Seq.top).second.first).intro.proof)
  have h : Seq [read f] (rangeOn 23) :=
    Alpha.convert ((Seq.mp.liftTree b).mp Seq.top) (by decide +kernel)
  exact h.intro.proof

private def projectData : Rule (Relation.graph (rel f)) (data f) := by
  let p := Relation.graph (rel f)
  have h : Seq [p] p := Seq.top
  have k := (Seq.mp.liftTree (exactRead f)).mp h.first
  exact (Seq.pair (Seq.pair ((Seq.mp.liftTree (support f)).mp h.second)
    ((Seq.mp.liftTree (range f)).mp k)) k).intro.proof

def form (slots : Relation.Slots (rel f)) (sep : Tree (ex 23 (Relation.separated (rel f))))
    (fr : (ex 23 (data f)).occurs 60 = false) : Tree (ex 23 (data f)) := by
  have a := cut (bounded f) (Relation.make slots sep)
  have b := cut a (Stage.liftEx 23 (projectData f))
  exact (forgetOne 60 fr b).mp bothBounds

end LTF.UG2.Assignment