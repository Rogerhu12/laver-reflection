import LTF.C.IterationRow

namespace LTF.C.Hilbert.C2.Geometry.Iteration
open Formula
open Descent (edge)
open Stage (g elt mul)

private theorem freshFn {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def answer (r : Nat) := conj (ex 15 (edge r 13 15))
  (conj (all 15 (imp (edge r 13 15) (elt 15)))
    (all 14 (all 15 (imp (edge r 13 14) (imp (edge r 13 15) (eq 14 15))))))
private def packet (x y : Nat) := conj (elt 43) (conj (mul x y 43)
  (all 44 (imp (mul x y 44) (eq 43 44))))
private def agreesAt (r x y : Nat) := all 44 (iff (edge r 13 44) (mul x y 44))
private def resultAt (r : Nat) := all 13 (imp (elt 13) (answer r))

private def convert : Rule (agreesAt 60 61 62) (imp (ex 43 (packet 61 62)) (answer 60)) := by
  let Γ := [packet 61 62,ex 43 (packet 61 62),agreesAt 60 61 62]
  have h : Seq Γ (packet 61 62) := Seq.top
  have d : Seq Γ (agreesAt 60 61 62) := Seq.top.weak.weak
  have u : Seq Γ (iff (edge 60 13 43) (mul 61 62 43)) := d.inst 43 (by decide)
  have a : Seq Γ (iff (edge 60 13 14) (mul 61 62 14)) := d.inst 14 (by decide)
  have b : Seq Γ (iff (edge 60 13 15) (mul 61 62 15)) := d.inst 15 (by decide)
  have m : Seq Γ (imp (mul 61 62 14) (eq 43 14)) := h.second.second.inst 14 (by decide)
  have n : Seq Γ (imp (mul 61 62 15) (eq 43 15)) := h.second.second.inst 15 (by decide)
  have e : Seq Γ (ex 15 (edge 60 13 15)) := by
    let z := all 15 (neg (edge 60 13 15))
    have s : Seq (z::Γ) z := Seq.top
    exact Seq.deny (u.second.mp h.second.first).weak (s.inst 43 (by decide))
  have v : Seq (edge 60 13 15::Γ) (eq 43 15) := n.weak.mp (b.first.weak.mp Seq.top)
  have k : Seq (edge 60 13 15::Γ) (elt 15) := eqMove v h.first.weak rfl
  have l : Seq (edge 60 13 15::edge 60 13 14::Γ) (eq 14 15) := by
    have x : Seq (edge 60 13 14::Γ) (eq 43 14) := m.weak.mp (a.first.weak.mp Seq.top)
    exact eqMove x.weak (v.intro.weak.weak.mp Seq.top) rfl
  have f := Seq.gen 15 k.intro (freshFn (by decide))
  have j := Seq.gen 15 l.intro.intro (freshFn (by decide))
  have z : Seq Γ (answer 60) := Seq.pair e (Seq.pair f (Seq.gen 14 j (freshFn (by decide))))
  have w : Seq [ex 43 (packet 61 62),agreesAt 60 61 62] (answer 60) :=
    Seq.obtainEx Seq.top z (freshFn (by decide)) (by decide)
  exact w.intro.intro.proof

private def transferred := Tree.generalize 60 (Tree.generalize 61 (Tree.generalize 62 convert))

private def collect : Rule (resultAt 60) (functionAt 60) := by
  have h : Seq [resultAt 60] (resultAt 60) := Seq.top
  have a : Seq [elt 13,resultAt 60] (answer 60) := h.spec.weak.mp Seq.top
  have x := Seq.gen 13 a.first.intro (freshFn (by decide))
  have y := Seq.gen 13 a.second.first.intro (freshFn (by decide))
  have z := Seq.gen 13 a.second.second.intro (freshFn (by decide))
  exact (Seq.pair x (Seq.pair y z)).intro.proof

private def columnStep : Rule tableFacts (imp (Stage.column g) (functionAt 22)) := by
  let Γ := [elt 13,Stage.column g,tableFacts]
  have x : Seq Γ (elt 13) := Seq.top
  have t : Seq Γ tableFacts := Seq.top.weak.weak
  have c : Seq Γ (Stage.column g) := Seq.top.weak
  have a : Seq Γ (imp (conj (elt 13) (elt g)) (ex 43 (packet 13 g))) :=
    (t.first.inst 13 (by decide)).inst g (by decide)
  have k : Seq Γ (imp (elt 13) (all 43 (iff (edge 22 13 43) (mul 13 g 43)))) :=
    c.inst 13 (by decide)
  have b : Seq Γ (iff (edge 22 13 44) (mul 13 g 44)) := (k.mp x).inst 44 (by decide)
  have u : Seq Γ (imp (agreesAt 22 13 g) (imp (ex 43 (packet 13 g)) (answer 22))) :=
    (((Seq.mp.liftTree transferred).inst 22 (by decide)).inst 13 (by decide)).inst g (by decide)
  have v := (u.mp (Seq.gen 44 b (freshFn (by decide)))).mp (a.mp (Seq.pair x t.second))
  have f : Seq [Stage.column g,tableFacts] (imp (resultAt 22) (functionAt 22)) :=
    (Seq.mp.liftTree (Tree.generalize 60 collect)).inst 22 (by decide)
  exact (f.mp (Seq.gen 13 v.intro (freshFn (by decide)))).intro.intro.proof

private def rowStep : Rule tableFacts (imp fullRow (functionAt 54)) := by
  let Γ := [elt 13,fullRow,tableFacts]
  have x : Seq Γ (elt 13) := Seq.top
  have t : Seq Γ tableFacts := Seq.top.weak.weak
  have c : Seq Γ fullRow := Seq.top.weak
  have a : Seq Γ (imp (conj (elt g) (elt 13)) (ex 43 (packet g 13))) :=
    (t.first.inst g (by decide)).inst 13 (by decide)
  have k : Seq Γ (iff (edge 54 13 44) (conj (elt 13) (mul g 13 44))) :=
    (c.inst 13 (by decide)).inst 44 (by decide)
  have b : Seq Γ (iff (edge 54 13 44) (mul g 13 44)) :=
    Seq.pair (Seq.intro (k.first.weak.mp Seq.top).second)
      (Seq.intro (k.second.weak.mp (Seq.pair x.weak Seq.top)))
  have u : Seq Γ (imp (agreesAt 54 g 13) (imp (ex 43 (packet g 13)) (answer 54))) :=
    (((Seq.mp.liftTree transferred).inst 54 (by decide)).inst g (by decide)).inst 13 (by decide)
  have v := (u.mp (Seq.gen 44 b (freshFn (by decide)))).mp (a.mp (Seq.pair t.second x))
  have f : Seq [fullRow,tableFacts] (imp (resultAt 54) (functionAt 54)) :=
    (Seq.mp.liftTree (Tree.generalize 60 collect)).inst 54 (by decide)
  exact (f.mp (Seq.gen 13 v.intro (freshFn (by decide)))).intro.intro.proof

def columnFunction : Rule selected (functionAt 22) := by
  have h : Seq [selected] selected := Seq.top
  have t := (Seq.mp.liftTree selectedFacts).mp h
  exact (((Seq.mp.liftTree columnStep).mp t).mp h.second.first).intro.proof

def rowFunction : Rule leftGraphs (functionAt 54) := by
  have h : Seq [leftGraphs] leftGraphs := Seq.top
  have t := (Seq.mp.liftTree selectedFacts).mp h.first
  exact (((Seq.mp.liftTree rowStep).mp t).mp h.second.first).intro.proof

#print axioms columnFunction
#print axioms rowFunction
end LTF.C.Hilbert.C2.Geometry.Iteration
