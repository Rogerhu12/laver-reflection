import LTF.UP1.Graph

/-! P03. The diagonal on the carrier induces the identity on the generated
orbit. Its first positive return is the same one used by the input. -/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g elt mul)
open LTF.U1 LTF.U1.Arithmetic

namespace Identity

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def diagonal := Graph.specification eq 112

def make : Tree (ex 112 diagonal) :=
  Graph.existsGraph eq (by constructor <;> first | rfl | decide)

private def single : Rule (conj diagonal OrbitClosure.typed) (singleAt 112) := by
  let a := conj diagonal OrbitClosure.typed
  let Γ := [onOrbit 100,a]
  have h : Seq Γ a := Seq.top.weak
  have x : Seq Γ (onOrbit 100) := Seq.top
  have t : Seq Γ (imp (onOrbit 100) (elt 100)) := h.second.inst 100 (by decide)
  have u := t.mp x
  have k : Seq Γ (iff (edge 112 100 100) (Graph.cell eq 100 100)) :=
    h.first.spec.inst 100 (by decide)
  have e := k.second.mp (Seq.pair u (Seq.pair u (Seq.ax (.refl 100))))
  have m : Seq Γ (all 102 (imp (edge 112 100 102) (eq 100 102))) := by
    apply Seq.gen 102 _ (fresh (by decide))
    apply Seq.intro
    exact (h.first.spec.spec.first.weak.mp Seq.top).second.second
  let r := conj (onOrbit 101) (conj (edge 112 100 101)
    (all 102 (imp (edge 112 100 102) (eq 101 102))))
  have w : Seq Γ (ex 101 r) := by
    apply Seq.deny (Seq.pair x (Seq.pair e m)).weak
    have n : Seq (all 101 (neg r)::Γ) (all 101 (neg r)) := Seq.top
    exact n.inst 100 (by decide)
  exact (Seq.gen 100 w.intro (fresh (by decide))).intro.proof

private def source := conj (onOrbit 100) (conj (onOrbit 101) (mul 100 101 102))
private def target := conj (edge 112 100 103) (conj (edge 112 101 104) (edge 112 102 105))

private def morphism : Rule diagonal (preserve 112) := by
  let Γ := [target,source,diagonal]
  have h : Seq Γ diagonal := Seq.top.weak.weak
  have t : Seq Γ target := Seq.top
  have a : Seq Γ source := Seq.top.weak
  have u : Seq Γ (iff (edge 112 100 103) (Graph.cell eq 100 103)) :=
    h.spec.inst 103 (by decide)
  have v : Seq Γ (iff (edge 112 101 104) (Graph.cell eq 101 104)) :=
    (h.inst 101 (by decide)).inst 104 (by decide)
  have w : Seq Γ (iff (edge 112 102 105) (Graph.cell eq 102 105)) := by
    have h₀ : Seq [diagonal] diagonal := Seq.top
    have h' : Seq [diagonal] (all 100 (iff (edge 112 100 105) (Graph.cell eq 100 105))) :=
      Seq.gen 100 (h₀.spec.inst 105 (by decide)) (fresh (by decide))
    exact h'.weak.weak.inst 102 (by decide)
  have b : Seq Γ (mul 103 101 102) := eqMove (u.first.mp t.first).second.second
    a.second.second (by decide)
  have c : Seq Γ (mul 103 104 102) := eqMove (v.first.mp t.second.first).second.second
    b (by decide)
  have d : Seq Γ (mul 103 104 105) := eqMove (w.first.mp t.second.second).second.second
    c (by decide)
  have p : Seq [diagonal] (preserve 112) := by
    apply Seq.gen 100 _ (fresh (by decide))
    apply Seq.gen 101 _ (fresh (by decide))
    apply Seq.gen 102 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 103 _ (fresh (by decide))
    apply Seq.gen 104 _ (fresh (by decide))
    apply Seq.gen 105 _ (fresh (by decide))
    exact d.intro
  exact p.intro.proof

private def basis := conj OrbitClosure.typed (conj (elt I) (elt g))

private def liftIdentity : Rule (conj diagonal basis) (conj (endo 112) (edge 112 g g)) := by
  let a := conj diagonal basis
  have h : Seq [a] a := Seq.top
  have i := h.second.second.first
  have x := h.second.second.second
  have u : Seq [a] (iff (edge 112 I I) (Graph.cell eq I I)) :=
    (h.first.inst I (by decide)).inst I (by decide)
  have v : Seq [a] (iff (edge 112 g g) (Graph.cell eq g g)) :=
    (h.first.inst g (by decide)).inst g (by decide)
  have b := u.second.mp (Seq.pair i (Seq.pair i (Seq.ax (.refl I))))
  have c := v.second.mp (Seq.pair x (Seq.pair x (Seq.ax (.refl g))))
  have s := (Seq.mp.liftTree single).mp (Seq.pair h.first h.second.first)
  have p := (Seq.mp.liftTree morphism).mp h.first
  exact (Seq.pair (Seq.pair s (Seq.pair b p)) c).intro.proof

private def atLength : Rule (edge 112 I I) (imp (hit 70) (mapped 112 70)) := by
  let Γ := [hit 70,edge 112 I I]
  let r := conj (left 70 152) (edge 112 152 I)
  have u : Seq Γ (conj (hit 70) (edge 112 I I)) := Seq.pair Seq.top Seq.top.weak
  have d : Seq Γ (ex 152 r) := by
    apply Seq.deny u.weak
    have n : Seq (all 152 (neg r)::Γ) (all 152 (neg r)) := Seq.top
    exact n.inst I (by decide)
  exact d.intro.intro.proof

private def before : Rule diagonal (imp (mapped 112 151) (hit 151)) := by
  let Γ := [mapped 112 151,diagonal]
  have h : Seq Γ diagonal := Seq.top.weak
  have e : Seq Γ (iff (edge 112 152 I) (Graph.cell eq 152 I)) :=
    (h.inst 152 (by decide)).inst I (by decide)
  have r : Seq Γ (hit 151) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let q := conj (left 151 152) (edge 112 152 I)
    have a : Seq (q::Γ) q := Seq.top
    exact eqMove (e.first.weak.mp a.second).second.second a.first (by decide)
  exact r.intro.intro.proof

private def problem := conj basis length
private def answer := conj (image 112 70) (edge 112 g g)

private def solve : Rule problem (imp diagonal answer) := by
  let Γ := [diagonal,problem]
  have h : Seq Γ problem := Seq.top.weak
  have d : Seq Γ diagonal := Seq.top
  have k := (Seq.mp.liftTree liftIdentity).mp (Seq.pair d h.first)
  have l := h.second
  have v := ((Seq.mp.liftTree atLength).mp k.first.second.first).mp l.second.second.first
  have s := (Seq.mp.liftTree before).mp d
  have m : Seq Γ (all 151 (imp (mem 151 70) (imp (pos 151) (neg (mapped 112 151))))) := by
    apply Seq.gen 151 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.deny (s.weak.weak.weak.mp Seq.top)
      (((l.second.second.second.spec.weak.mp Seq.top).weak.mp Seq.top).weak)
  have b : Seq Γ (lengthAt (mapped 112) 70) := Seq.pair l.first
    (Seq.pair l.second.first (Seq.pair v m))
  exact (Seq.pair (Seq.pair k.first b) k.second).intro.intro.proof

private def construct : Rule problem initial := by
  let Γ := [diagonal,problem]
  have w : Seq Γ answer := ((Seq.mp.liftTree solve).mp Seq.top.weak).mp Seq.top
  have r : Seq Γ initial := by
    apply Seq.deny w.weak
    let n := all 110 (neg (conj (image 110 70) (edge 110 g g)))
    have u : Seq (n::Γ) n := Seq.top
    exact u.inst 112 (by decide)
  exact (Seq.obtainEx (Seq.mp.liftTree make) r (fresh (by decide)) (by decide)).intro.proof

def derive : Rule counted initial := by
  have h : Seq [counted] counted := Seq.top
  have d := h.first.first.first
  have t := (Seq.mp.liftTree OrbitClosure.range).mp d
  have a : Seq [counted] problem := Seq.pair (Seq.pair t d.second.first.first) h.second.first
  exact ((Seq.mp.liftTree construct).mp a).intro.proof

end Identity

def identity : Rule counted initial := Identity.derive

#check identity
#print axioms identity
end LTF.UP1
