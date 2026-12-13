import LTF.UP1.ImageLive
import LTF.UP1.Translate

/-! Left translation by the common nonunit column, after the original
endomorphism. Its kernel along Q is exactly the unit test of the second
traversal in the image. -/
namespace LTF.UP1.Projection
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g elt mul)
open Orbit (Q)
open LTF.U1 LTF.U1.Arithmetic
open Composition (equation link)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def via (x y z : Nat) := conj (edge 110 x z) (conj (elt z) (mul 65 z y))
def route (x y : Nat) := ex 118 (via x y 118)
def graph := Graph.specification route 130
def mapping := conj Reduction.data (conj (endo 110) (equation 112))

def marked := conj mapping (edge 112 1 65)
def zeroAt (i : Nat) := ex 152 (conj (edge Q i 152) (edge 130 152 I))
def value (i : Nat) := ex 66 (conj (edge 112 i 66) (mul 65 66 I))
def iffZero := all 120 (iff (value 120) (zeroAt 120))
def laws := conj (endo 130) iffZero

private def make : Tree (ex 130 graph) := by
  have q := Graph.existsGraph route (by constructor <;> first | rfl | decide)
  have h : Seq [] (ex 130 graph) := by
    apply Seq.deny _ (Seq.mp.liftTree q).weak
    let n := all 130 (neg graph)
    have t : Seq [n] n := Seq.top
    exact Seq.gen 112 (t.inst 112 (by decide)) (fresh (by decide))
  exact h.proof

private def source := conj (edge Q 120 119) (edge 110 119 66)
private def witness := conj (edge 112 120 66) (mul 65 66 I)
private def premises := conj graph mapping

private def graphHit : Rule premises (imp witness (imp source (edge 130 119 I))) := by
  let Γ := [source,witness,premises]
  have h : Seq Γ premises := Seq.top.weak.weak
  have w : Seq Γ witness := Seq.top.weak
  have b : Seq Γ source := Seq.top
  have a : Seq Γ (iff (edge 130 119 I) (Graph.cell route 119 I)) :=
    (h.first.inst 119 (by decide)).inst I (by decide)
  have d := h.second.first
  have v := (Seq.mp.liftTree ImagePowers.unique).mp h.second.second.first.first
  have l : Seq Γ (imp (edge Q 120 119) (onOrbit 119)) :=
    ((Seq.mp.liftTree ImagePowers.hits).inst 120 (by decide)).inst 119 (by decide)
  have x := l.mp b.first
  have k : Seq Γ (imp (edge 110 119 66) (ImagePowers.output 119 66)) :=
    ((v.inst 119 (by decide)).mp x).inst 66 (by decide)
  have t := (Seq.mp.liftTree OrbitClosure.range).mp d
  have m : Seq Γ (imp (onOrbit 119) (elt 119)) := t.inst 119 (by decide)
  have n : Seq Γ (imp (onOrbit 66) (elt 66)) := t.inst 66 (by decide)
  have s : Seq Γ (via 119 I 66) := Seq.pair b.second
    (Seq.pair (n.mp (k.mp b.second).first) w.second)
  have p : Seq Γ (route 119 I) := by
    apply Seq.deny s.weak
    let z := all 118 (neg (via 119 I 118))
    have u : Seq (z::Γ) z := Seq.top
    exact u.inst 66 (by decide)
  have e := a.second.mp (Seq.pair (m.mp x) (Seq.pair d.second.first.first.first p))
  exact e.intro.intro.intro.proof

private def forward : Rule premises (imp (value 120) (zeroAt 120)) := by
  let Γ := [value 120,premises]
  have h : Seq Γ premises := Seq.top.weak
  have e : Seq Γ (iff (edge 112 120 66) (link 120 66)) :=
    (h.second.second.second.inst 120 (by decide)).inst 66 (by decide)
  have k := (Seq.mp.liftTree graphHit).mp h
  have d : Seq Γ (zeroAt 120) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have w : Seq (witness::Γ) witness := Seq.top
    have l : Seq (witness::Γ) (ex 119 source) :=
      Alpha.convert (e.first.weak.mp w.first) (by decide)
    apply Seq.obtainEx l _ (fresh (by decide)) (by decide)
    let Δ := source::witness::Γ
    have x : Seq Δ source := Seq.top
    have t := (k.weak.mp w).weak.mp x
    apply Seq.deny (Seq.pair x.first t).weak
    let z := all 152 (neg (conj (edge Q 120 152) (edge 130 152 I)))
    have u : Seq (z::Δ) z := Seq.top
    exact u.inst 119 (by decide)
  exact d.intro.intro.proof

private def backward : Rule premises (imp (zeroAt 120) (value 120)) := by
  let Γ := [zeroAt 120,premises]
  have h : Seq Γ premises := Seq.top.weak
  have a : Seq Γ (iff (edge 130 152 I) (Graph.cell route 152 I)) :=
    (h.first.inst 152 (by decide)).inst I (by decide)
  have e : Seq Γ (iff (edge 112 120 66) (link 120 66)) :=
    (h.second.second.second.inst 120 (by decide)).inst 66 (by decide)
  have d : Seq Γ (value 120) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let s := conj (edge Q 120 152) (edge 130 152 I)
    have w : Seq (s::Γ) s := Seq.top
    have t : Seq (s::Γ) (ex 66 (via 152 I 66)) :=
      Alpha.convert (a.first.weak.mp w.second).second.second (by decide)
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    let Δ := via 152 I 66::s::Γ
    have v : Seq Δ (via 152 I 66) := Seq.top
    have l : Seq Δ (link 120 66) := by
      apply Seq.deny (Seq.pair w.first.weak v.first).weak
      let n := all 118 (neg (conj (edge Q 120 118) (edge 110 118 66)))
      have b : Seq (n::Δ) n := Seq.top
      exact b.inst 152 (by decide)
    exact Seq.witness 66 (Seq.pair (e.second.weak.weak.mp l) v.second.second)
  exact d.intro.intro.proof

def characterize : Rule premises iffZero := by
  have h : Seq [premises] premises := Seq.top
  have w := Seq.pair ((Seq.mp.liftTree forward).mp h) ((Seq.mp.liftTree backward).mp h)
  exact (Seq.gen 120 w (fresh (by decide))).intro.proof

private def inOrbit : Rule marked (onOrbit 65) := by
  have h : Seq [marked] marked := Seq.top
  have t : Seq [marked] (iff (edge 112 1 65) (link 1 65)) :=
    (h.first.second.second.inst 1 (by decide)).inst 65 (by decide)
  have k : Seq [marked] (imp (edge Q 1 118) (onOrbit 118)) :=
    ((Seq.mp.liftTree ImagePowers.hits).inst 1 (by decide)).inst 118 (by decide)
  have v := (Seq.mp.liftTree ImagePowers.unique).mp h.first.second.first.first
  have d : Seq [marked] (onOrbit 65) := by
    apply Seq.obtainEx (t.first.mp h.second) _ (fresh (by decide)) (by decide)
    let c := conj (edge Q 1 118) (edge 110 118 65)
    have u : Seq [c,marked] c := Seq.top
    have s : Seq [c,marked] (imp (edge 110 118 65) (ImagePowers.output 118 65)) :=
      (((v.inst 118 (by decide)).weak.mp (k.weak.mp u.first))).inst 65 (by decide)
    exact (s.mp u.second).first
  exact d.intro.proof

private def composite : Rule (conj Reduction.data
    (conj (endo 110) (conj (onOrbit 65) graph))) (endo 130) := by
  let s := Tree.generalize 114 (Tree.generalize 112 Shrink.translate)
  have h : Seq [] (imp (conj Reduction.data
      (conj (endo 110) (conj (onOrbit 65) graph))) (endo 130)) :=
    ((Seq.mp.liftTree s).inst 65 (by decide)).inst 130 (by decide)
  exact h.proof

def derive : Rule marked (ex 130 laws) := by
  have h : Seq [marked] marked := Seq.top
  have u := (Seq.mp.liftTree inOrbit).mp h
  have d : Seq [marked] (ex 130 laws) := by
    apply Seq.obtainEx (Seq.mp.liftTree make) _ (fresh (by decide)) (by decide)
    have a : Seq [graph,marked] graph := Seq.top
    have l := (Seq.mp.liftTree composite).mp
      (Seq.pair h.first.first.weak (Seq.pair h.first.second.first.weak (Seq.pair u.weak a)))
    have r := (Seq.mp.liftTree characterize).mp (Seq.pair a h.first.weak)
    exact Seq.witness 130 (Seq.pair l r)
  exact d.intro.proof

end LTF.UP1.Projection
