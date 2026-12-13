import LTF.UP1.Double
import LTF.UP1.Composition

/-! The common column in the projected orbit kills the current live
generator. Recover an actual input of that column and use it in the
graph of the translated row. -/
namespace LTF.UP1.Shrink
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g elt mul)
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def marked := Half.marked.change Orbit.Q 122
def halfIndex := conj (succAt 1 121) (conj (nat 121) (conj (pos 121) (twice 121 111)))
def projected := ex 122 (conj (Composition.equation 122)
  (ex 1 (ex 65 (conj marked (ex 121 halfIndex)))))

private def system := conj current (conj (Composition.equation 122) marked)

private def onProjected : Rule system (ex 13 (edge 122 13 114)) := by
  have h : Seq [system] system := Seq.top
  have y := (Seq.mp.liftTree OrbitClosure.generator).mp h.first.first
  have v := h.first.second.second.second.second.first
  have k : Seq [system] (iff (edge 122 13 114)
      (ex 118 (conj (edge Orbit.Q 13 118) (edge 110 118 114)))) :=
    (h.second.first.inst 13 (by decide)).inst 114 (by decide)
  have r : Seq [system] (ex 13 (edge 122 13 114)) := by
    apply Seq.obtainEx y _ (fresh (by decide)) (by decide)
    let Γ := [edge Orbit.Q 13 g,system]
    have a : Seq Γ (edge Orbit.Q 13 g) := Seq.top
    apply Seq.witness 13
    apply k.second.weak.mp
    apply Seq.deny (Seq.pair a v.weak).weak
    let t := all 118 (neg (conj (edge Orbit.Q 13 118) (edge 110 118 114)))
    exact (Seq.top : Seq (t::Γ) t).inst g (by decide)
  exact r.intro.proof

private def commonHit : Rule system (mul 114 65 I) := by
  have h : Seq [system] system := Seq.top
  have m : Seq [system] (imp (ex 13 (edge 122 13 114))
      (imp (neg (eq 114 I)) (mul 114 65 I))) :=
    h.second.second.second.second.inst 114 (by decide)
  have k := (Seq.mp.liftTree onProjected).mp h
  exact ((m.mp k).mp h.first.second.second.second.second.second).intro.proof

private def setup := conj system (conj graph (succAt 1 121))
private def source := conj (edge Orbit.Q 1 119) (edge 110 119 65)

private def hit : Seq [source,setup] (mapped 112 121) := by
  let Γ := [source,setup]
  have a : Seq Γ source := Seq.top
  have h : Seq Γ setup := Seq.top.weak
  have z := h.first.first.first
  have m := (Seq.mp.liftTree commonHit).mp h.first
  have t : Seq Γ (imp (edge Orbit.Q 1 119) (elt 119)) :=
    ((((Seq.mp.liftTree LeftGraph.derive).mp z).second.first.inst 1 (by decide))).inst 119
      (by decide)
  have v : Seq Γ (iff (edge 112 119 I) (Graph.cell product 119 I)) :=
    (h.second.first.inst 119 (by decide)).inst I (by decide)
  have p : Seq Γ (product 119 I) := by
    have w : Seq Γ (factor 119 I 65) :=
      Seq.pair a.second (Seq.pair h.first.second.second.second.first.second.first m)
    apply Seq.deny w.weak
    let b := all 118 (neg (factor 119 I 118))
    exact (Seq.top : Seq (b::Γ) b).inst 65 (by decide)
  have e := v.second.mp (Seq.pair (t.mp a.first) (Seq.pair z.second.first.first.first p))
  have l : Seq Γ (left 121 119) := by
    apply Seq.intro
    apply Seq.deny (Seq.pair h.second.second a.first).weak.weak
    let q := neg (conj (vacuous 121) (eq 119 I))
    let b := all 150 (neg (conj (succAt 150 121) (edge Orbit.Q 150 119)))
    exact (Seq.top : Seq (b::q::Γ) b).inst 1 (by decide)
  apply Seq.deny (Seq.pair l e).weak
  let b := all 152 (neg (conj (left 121 152) (edge 112 152 I)))
  exact (Seq.top : Seq (b::Γ) b).inst 119 (by decide)

def projectedHit : Rule setup (mapped 112 121) := by
  have h : Seq [setup] setup := Seq.top
  have u : Seq [setup] (iff (edge 122 1 65)
      (ex 118 (conj (edge Orbit.Q 1 118) (edge 110 118 65)))) :=
    (h.first.second.first.inst 1 (by decide)).inst 65 (by decide)
  have y : Seq [setup] (ex 119 source) :=
    Alpha.convert (u.first.mp h.first.second.second.first) (by decide)
  exact (Seq.obtainEx y hit (fresh (by decide)) (by decide)).intro.proof

def fromProjection : Rule (conj (conj current graph) projected) halfWitness := by
  let p := conj (conj current graph) projected
  have h : Seq [p] p := Seq.top
  let a := conj marked (ex 121 halfIndex)
  let b := conj (Composition.equation 122) (ex 1 (ex 65 a))
  have d : Seq [p] halfWitness := by
    apply Seq.obtainEx h.second _ (fresh (by decide)) (by decide)
    have u : Seq [b,p] b := Seq.top
    apply Seq.obtainEx u.second _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have y : Seq [a,ex 65 a,b,p] a := Seq.top
    apply Seq.obtainEx y.second _ (fresh (by decide)) (by decide)
    let Γ := [halfIndex,a,ex 65 a,b,p]
    have v : Seq Γ halfIndex := Seq.top
    have t : Seq Γ setup := Seq.pair (Seq.pair h.first.first.weak.weak.weak.weak
      (Seq.pair u.first.weak.weak.weak y.first.weak))
      (Seq.pair h.first.second.weak.weak.weak.weak v.first)
    have r := (Seq.mp.liftTree projectedHit).mp t
    exact Seq.witness 121 (Seq.pair v.second.first
      (Seq.pair v.second.second.first (Seq.pair r v.second.second.second)))
  exact d.intro.proof

def fromCommon (d : Rule current projected) : Rule families shorter := by
  have h : Seq [conj current graph] (conj current graph) := Seq.top
  have k := (Seq.mp.liftTree d).mp h.first
  have c := ((Seq.mp.liftTree fromProjection).mp (Seq.pair h k)).intro.proof
  exact Tree.mp consume (compareAtHalf c Double.monotone)

end LTF.UP1.Shrink
