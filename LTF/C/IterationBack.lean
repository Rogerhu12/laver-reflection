import LTF.C.IterationDefs

namespace LTF.C.Hilbert.C2.Geometry.Iteration
open Formula
open Descent (edge)
open Stage (g)

set_option maxRecDepth 8192

private theorem freeHere {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def preds (u : Nat) := all 3 (iff (mem 3 u) (imp (neg (eq 3 101)) (eq 3 4)))

/-- Foundation on the pair of predecessors rules out a two-cycle. -/
def predEq : Tree (imp (succAt 101 5) (imp (succAt 4 5) (eq 101 4))) := by
  let Γ := [neg (eq 101 4),succAt 4 5,succAt 101 5]
  have n : Seq Γ (neg (eq 101 4)) := Seq.top
  have a : Seq Γ (succAt 101 5) := Seq.top.weak.weak
  have b : Seq Γ (succAt 4 5) := Seq.top.weak
  have x : Seq Γ (mem 101 5) :=
    (a.inst 101 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 101)))
  have y : Seq Γ (mem 4 5) :=
    (b.inst 4 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 4)))
  have m : Seq Γ (neg (eq 4 101)) := by
    have e : Seq (eq 4 101::Γ) (neg (eq 101 101)) := eqMove Seq.top n.weak rfl
    exact Seq.deny (Seq.ax (.refl 101)) e
  have xy : Seq Γ (mem 101 4) := by
    have h : Seq Γ (imp (neg (mem 101 4)) (eq 101 4)) := (b.inst 101 (by decide)).first.mp x
    exact Seq.raa (h.weak.mp Seq.top) n.weak
  have yx : Seq Γ (mem 4 101) := by
    have h : Seq Γ (imp (neg (mem 4 101)) (eq 4 101)) := (a.inst 4 (by decide)).first.mp y
    exact Seq.raa (h.weak.mp Seq.top) m.weak
  have s : Seq Γ (ex 2 (preds 2)) := ((Seq.ax .pair).inst 101 (by decide)).inst 4 (by decide)
  have t : Seq Γ (ex 30 (preds 30)) := Alpha.convert s (by decide)
  have d : Seq Γ (eq 101 4) := by
    apply Seq.obtainEx t _ (freeHere (by decide)) (by decide)
    let Δ := preds 30::Γ
    have p : Seq Δ (preds 30) := Seq.top
    have l : Seq Δ (mem 101 30) :=
      (p.inst 101 (by decide)).second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 101)) Seq.top))
    have r : Seq Δ (mem 4 30) := (p.inst 4 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 4)))
    have nz : Seq Δ (neg (vacuous 30)) := by
      have z : Seq (vacuous 30::Δ) (vacuous 30) := Seq.top
      exact Seq.deny l.weak (z.inst 101 (by decide))
    apply Seq.obtainEx ((foundationAt 30 (by decide)).mp nz) _ (freeHere (by decide)) (by decide)
    let Θ := memberMin 30::Δ
    have w : Seq Θ (memberMin 30) := Seq.top
    have f : Seq Θ (imp (neg (eq 1 101)) (eq 1 4)) := (p.inst 1 (by decide)).first.weak.mp w.first
    have h : Seq Θ (neg (eq 1 101)) := by
      have i : Seq Θ (imp (mem 4 1) (neg (mem 4 30))) := w.second.inst 4 (by decide)
      have j : Seq (eq 1 101::Θ) (imp (mem 4 101) (neg (mem 4 30))) := eqMove Seq.top i.weak rfl
      exact Seq.deny r.weak.weak (j.mp yx.weak.weak.weak)
    have i : Seq Θ (imp (mem 101 1) (neg (mem 101 30))) := w.second.inst 101 (by decide)
    have j : Seq Θ (imp (mem 101 4) (neg (mem 101 30))) := eqMove (f.mp h) i rfl
    exact Seq.boom l.weak (j.mp xy.weak.weak)
  exact (Seq.raa d n).intro.intro.proof

private def cell (i : Nat) := conj (succAt 101 i) (conj (edge 55 101 102) (edge 22 102 15))

private def nonzero : Rule (step 55 22 4 15) (neg (vacuous 4)) := by
  have d : Seq [step 55 22 4 15] (neg (vacuous 4)) := by
    have t : Seq [step 55 22 4 15] (ex 101 (ex 102 (cell 4))) := Seq.top
    apply Seq.obtainEx t _ (freeHere (by decide)) (by decide)
    have u : Seq [ex 102 (cell 4),step 55 22 4 15] (ex 102 (cell 4)) := Seq.top
    apply Seq.obtainEx u _ (freeHere (by decide)) (by decide)
    let Γ := [cell 4,ex 102 (cell 4),step 55 22 4 15]
    have w : Seq Γ (cell 4) := Seq.top
    have m : Seq Γ (mem 101 4) :=
      (w.first.inst 101 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 101)))
    have n : Seq (vacuous 4::Γ) (vacuous 4) := Seq.top
    exact Seq.deny m.weak (n.inst 101 (by decide))
  exact d.intro.proof

def initial : Rule (conj (baseAt 55) (unfoldAt 55 22)) initialQ := by
  let p := conj (baseAt 55) (unfoldAt 55 22)
  have d : Seq [p] initialQ := by
    apply Seq.gen 4 _ (freeHere (by decide))
    apply Seq.intro
    have u : Seq [vacuous 4,p] p := Seq.top.weak
    refine Seq.pair (u.first.spec.mp Seq.top) ?_
    apply Seq.gen 15 _ (freeHere (by decide))
    apply Seq.intro
    let Γ := [neg (eq 15 g),edge 55 4 15,vacuous 4,p]
    have h : Seq Γ p := Seq.top.weak.weak.weak
    have n : Seq Γ (neg (eq 15 g)) := Seq.top
    have f : Seq Γ (neg (first 4 15)) := by
      have b : Seq (first 4 15::Γ) (first 4 15) := Seq.top
      exact Seq.deny b.second n.weak
    have r : Seq Γ (imp (edge 55 4 15) (imp (neg (first 4 15)) (step 55 22 4 15))) :=
      (h.second.inst 4 (by decide)).inst 15 (by decide)
    have z : Seq Γ (vacuous 4) := Seq.top.weak.weak
    exact Seq.raa z ((Seq.mp.liftTree nonzero).mp ((r.mp Seq.top.weak).mp f))
  exact d.intro.proof

def back : Rule (unfoldAt 55 22) (backAt 55 22) := by
  have d : Seq [unfoldAt 55 22] (backAt 55 22) := by
    apply Seq.gen 4 _ (freeHere (by decide))
    apply Seq.gen 5 _ (freeHere (by decide))
    apply Seq.intro
    apply Seq.gen 15 _ (freeHere (by decide))
    apply Seq.intro
    let Γ := [edge 55 5 15,succAt 4 5,unfoldAt 55 22]
    have s : Seq Γ (succAt 4 5) := Seq.top.weak
    have m : Seq Γ (mem 4 5) :=
      (s.inst 4 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 4)))
    have b : Seq (first 5 15::Γ) (first 5 15) := Seq.top
    have f : Seq Γ (neg (first 5 15)) := Seq.deny m.weak (b.first.inst 4 (by decide))
    have u : Seq Γ (unfoldAt 55 22) := Seq.top.weak.weak
    have r : Seq Γ (imp (edge 55 5 15) (imp (neg (first 5 15)) (step 55 22 5 15))) :=
      (u.inst 5 (by decide)).inst 15 (by decide)
    have t : Seq Γ (ex 101 (ex 102 (cell 5))) := (r.mp Seq.top).mp f
    apply Seq.obtainEx t _ (freeHere (by decide)) (by decide)
    have y : Seq (ex 102 (cell 5)::Γ) (ex 102 (cell 5)) := Seq.top
    apply Seq.obtainEx y _ (freeHere (by decide)) (by decide)
    let Δ := cell 5::ex 102 (cell 5)::Γ
    have w : Seq Δ (cell 5) := Seq.top
    have e := ((Seq.mp.liftTree predEq).mp w.first).mp s.weak.weak
    have a : Seq Δ (conj (edge 55 4 102) (edge 22 102 15)) := eqMove e w.second (by decide)
    let v := all 13 (neg (conj (edge 55 4 13) (edge 22 13 15)))
    have n : Seq (v::Δ) v := Seq.top
    exact Seq.deny a.weak (n.inst 102 (by decide))
  exact d.intro.proof

#print axioms initial
#print axioms back
end LTF.C.Hilbert.C2.Geometry.Iteration
