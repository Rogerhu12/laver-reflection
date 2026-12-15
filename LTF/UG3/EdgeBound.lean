import LTF.UG3.EdgeTest

/-! A bound on either coordinate follows from a bound on the graph.
    In particular the existential output in a cut test may always
    be read in the ambient set. -/
namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Restriction (unordered)
open Descent (edge)
set_option maxRecDepth 8192

private theorem fresh {i Γ} (f : clear i Γ = true) : Fresh i Γ := by
  intro p h
  simpa using List.all_eq_true.mp f p h

def inside := conj (Endpoint.trans 210) (mem 211 210)
def ends := conj (mem 212 210) (mem 213 210)
private def rest := conj (unordered 9 212 213 11) (unordered 7 8 9 12)
private def start := conj (singleton 8 212 10) (ex 9 rest)
private def arguments := conj (mem 7 211) (ex 8 start)

def parts : Rule inside (imp (edge 211 212 213) ends) := by
  let Γ := [rest,start,arguments,edge 211 212 213,inside]
  have a : Seq Γ inside := Seq.top.weak.weak.weak.weak
  have h : Seq Γ rest := Seq.top
  have g : Seq Γ arguments := Seq.top.weak.weak
  have u := space a.first (Alpha.convert a.first (by decide))
    (by decide) (by decide) (by decide) (by decide)
  have t : Seq Γ (iff (mem 9 7) (imp (neg (eq 9 8)) (eq 9 9))) :=
    h.second.inst 9 (by decide)
  have v := t.second.mp (Seq.intro (Seq.ax (.refl 9)))
  have z := (u.down ((u.down a.second).mp g.first)).mp v
  have l : Seq Γ (iff (mem 212 9) (imp (neg (eq 212 212)) (eq 212 213))) :=
    h.first.inst 212 (by decide)
  have r : Seq Γ (iff (mem 213 9) (imp (neg (eq 213 212)) (eq 213 213))) :=
    h.first.inst 213 (by decide)
  have x := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 212)) Seq.top))
  have y := r.second.mp (Seq.intro (Seq.ax (.refl 213)))
  have d : Seq Γ ends := Seq.pair ((u.down z).mp x) ((u.down z).mp y)
  have b : Seq [start,arguments,edge 211 212 213,inside] start := Seq.top
  have c := Seq.obtainEx b.second d (fresh (by decide)) (by decide)
  have k : Seq [arguments,edge 211 212 213,inside] arguments := Seq.top
  have m := Seq.obtainEx k.second c (fresh (by decide)) (by decide)
  have f : Seq [edge 211 212 213,inside] (edge 211 212 213) := Seq.top
  exact (Seq.obtainEx f m (fresh (by decide)) (by decide)).intro.intro.proof

def components := Tree.generalize 210 (.generalize 211 (.generalize 212 (.generalize 213 parts)))

variable {Γ : List Formula} {r g x y : Nat}
def edgeTest (a : Room r g x y) (u : Seq Γ (ambient r)) (d : Seq Γ (mem g r))
    (l : Seq Γ (mem x r)) (b : Seq Γ (mem y r)) : Relativize.Same Γ r (edge g x y) :=
  (Seq.mp.liftTree (graphEntry a)).mp (Seq.pair u (Seq.pair d (Seq.pair l b)))

end LTF.UG3.Inward
