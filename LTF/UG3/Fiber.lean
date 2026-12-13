import LTF.UG3.Filter

namespace LTF.UG3.Iterate
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Descent (edge)
open Stage (elt g)
open Statement (inductiveAtZero)

/-- A typed entry which exhausts its entire fiber. -/
def entry (u i x : Nat) := conj (elt x)
  (conj (edge u i x) (all 15 (imp (edge u i 15) (eq 15 x))))
def fiber (u i : Nat) := ex 3 (entry u i 3)
def input := conj (elt g) (conj (function 60) (laws 60 61))

private def base : Seq [input] (Induction.base (fiber 61 0)) := by
  have h : Seq [input] input := Seq.top
  change Seq [input] (all 4 (imp (vacuous 4) (fiber 61 4)))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  have a : Seq [vacuous 4,input] (entry 61 4 g) :=
    Seq.pair h.first.weak (h.second.second.first.spec.weak.mp Seq.top)
  apply Seq.deny a.weak
  exact (Seq.top (p := all 3 (neg (entry 61 4 3)))).inst g (by decide)

private def ctx := [out 60 3,entry 61 4 3,succAt 4 5,fiber 61 4,input]

private def advance : Seq ctx (edge 61 5 43) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak
  have x : Seq ctx (entry 61 4 3) := Seq.top.weak
  have y : Seq ctx (out 60 3) := Seq.top
  have a : Seq ctx (imp (edge 61 4 3) (imp (edge 60 3 43) (edge 61 5 43))) :=
    (((h.second.second.second.first.spec.spec.mp Seq.top.weak.weak).inst 3
      (by decide))).inst 43 (by decide)
  exact (a.mp x.second.first).mp y.second.first

private def unique : Seq ctx (all 15 (imp (edge 61 5 15) (eq 15 43))) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak
  have x : Seq ctx (entry 61 4 3) := Seq.top.weak
  have y : Seq ctx (out 60 3) := Seq.top
  have r := (h.second.second.second.second.first.spec.spec.mp Seq.top.weak.weak).spec
  have u : Seq ctx (imp (edge 61 4 13) (eq 13 3)) := x.second.second.inst 13 (by decide)
  have q : Seq ctx (imp (edge 60 3 15) (eq 43 15)) := y.second.second.inst 15 (by decide)
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.obtainEx (r.weak.mp (Seq.top (p := edge 61 5 15))) _ (fresh (by decide)) (by decide)
  let p := conj (edge 61 4 13) (edge 60 13 15)
  let Γ := p::edge 61 5 15::ctx
  have d : Seq Γ p := Seq.top
  have a : Seq Γ (edge 60 3 15) := eqMove (u.weak.weak.mp d.first) d.second (by decide)
  apply Seq.raa (Seq.ax (.refl 15))
  exact eqMove (q.weak.weak.mp a).weak (Seq.top (p := neg (eq 15 43))) rfl

private def step : Seq [input] (Induction.step (fiber 61 0)) := by
  change Seq [input] (all 4 (imp (fiber 61 4) (all 5 (imp (succAt 4 5) (fiber 61 5)))))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  let Γ := [entry 61 4 3,succAt 4 5,fiber 61 4,input]
  have h : Seq Γ input := Seq.top.weak.weak.weak
  have e : Seq Γ (entry 61 4 3) := Seq.top
  have f : Seq Γ (imp (elt 3) (ex 43 (out 60 3))) := h.second.first.inst 3 (by decide)
  apply Seq.obtainEx (Seq.top (p := fiber 61 4) (Γ := [input])).weak _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx (f.mp e.first) _ (fresh (by decide)) (by decide)
  have u : Seq ctx (entry 61 5 43) :=
    Seq.pair (Seq.top (p := out 60 3)).first (Seq.pair advance unique)
  apply Seq.deny u.weak
  exact (Seq.top (p := all 3 (neg (entry 61 5 3)))).inst 43 (by decide)

def allFibers : Rule input (Induction.result (fiber 61 0)) := by
  have t := Induction.proof (fiber 61 0)
    ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree t).mp base).mp step).intro.proof

def indexDomain (u : Nat) := all 0 (iff inductiveAtZero (ex 3 (edge u 0 3)))
def recurrence (s u : Nat) := all 0 (all 3 (imp (edge u 0 3)
  (all 5 (imp (succAt 0 5) (all 4 (iff (edge u 5 4) (edge s 3 4)))))))

private def indices : Seq [input] (indexDomain 61) := by
  have h : Seq [input] input := Seq.top
  have a : Seq [input] (imp (edge 61 0 3) (conj inductiveAtZero (elt 3))) :=
    (h.second.second.second.second.second.inst 0 (by decide)).inst 3 (by decide)
  apply Seq.gen 0 _ (fresh (by decide))
  apply Seq.pair
  · apply Seq.intro
    have j := ((Seq.mp.liftTree allFibers).mp h).spec
    apply Seq.obtainEx (j.weak.mp (Seq.top (p := inductiveAtZero))) _ (fresh (by decide)) (by decide)
    have u : Seq [entry 61 0 3,inductiveAtZero,input] (entry 61 0 3) := Seq.top
    exact Seq.witness 3 u.second.first
  · apply Seq.intro
    apply Seq.obtainEx (Seq.top (p := ex 3 (edge 61 0 3))) _ (fresh (by decide)) (by decide)
    exact (a.weak.weak.mp Seq.top).first

private def fromEntry : Rule input (imp (edge 61 0 3) (entry 61 0 3)) := by
  let Γ := [edge 61 0 3,input]
  have h : Seq Γ input := Seq.top.weak
  have a : Seq Γ (imp (edge 61 0 3) (conj inductiveAtZero (elt 3))) :=
    (h.second.second.second.second.second.inst 0 (by decide)).inst 3 (by decide)
  have b : Seq Γ (ex 14 (entry 61 0 14)) := by
    have c : Seq [input] (imp inductiveAtZero (ex 14 (entry 61 0 14))) := by
      apply Seq.intro
      have k : Seq [inductiveAtZero,input] (ex 3 (entry 61 0 3)) :=
        ((Seq.mp.liftTree allFibers).mp Seq.top.weak).spec.mp Seq.top
      apply Seq.obtainEx k _ (fresh (by decide)) (by decide)
      apply Seq.deny (Seq.top (p := entry 61 0 3)).weak
      exact (Seq.top (p := all 14 (neg (entry 61 0 14)))).inst 3 (by decide)
    exact c.weak.mp (a.mp Seq.top).first
  have v : Seq Γ (entry 61 0 3) := by
    apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
    have r : Seq (entry 61 0 14::Γ) (entry 61 0 14) := Seq.top
    have e : Seq (entry 61 0 14::Γ) (imp (edge 61 0 3) (eq 3 14)) :=
      r.second.second.inst 3 (by decide)
    apply Seq.raa r.weak
    exact eqMove (e.mp Seq.top.weak).weak (Seq.top (p := neg (entry 61 0 3))) (by decide)
  exact v.intro.intro.proof

private def eqn : Seq [input] (recurrence 60 61) := by
  let Γ := [succAt 0 5,edge 61 0 3,input]
  have h : Seq Γ input := Seq.top.weak.weak
  have e : Seq Γ (edge 61 0 3) := Seq.top.weak
  have x := ((Seq.mp.liftTree fromEntry).mp h).mp e
  have j : Seq Γ (imp (edge 61 0 13) (eq 13 3)) := x.second.second.inst 13 (by decide)
  have r : Seq Γ (all 5 (imp (succAt 0 5) (all 15 (imp (edge 61 5 15)
      (before 60 61 0 15))))) := h.second.second.second.second.first.inst 0 (by decide)
  have v : Seq Γ (imp (edge 61 5 4) (before 60 61 0 4)) :=
    (r.spec.mp Seq.top).inst 4 (by decide)
  have p : Seq Γ (all 5 (imp (succAt 0 5) (all 13 (all 15 (imp (edge 61 0 13)
      (imp (edge 60 13 15) (edge 61 5 15))))))) := h.second.second.second.first.inst 0 (by decide)
  have f : Seq Γ (imp (edge 61 0 3) (imp (edge 60 3 4) (edge 61 5 4))) :=
    ((p.spec.mp Seq.top).inst 3 (by decide)).inst 4 (by decide)
  have b : Seq Γ (imp (edge 61 5 4) (edge 60 3 4)) := by
    apply Seq.intro
    apply Seq.obtainEx (v.weak.mp (Seq.top (p := edge 61 5 4))) _ (fresh (by decide)) (by decide)
    let t := conj (edge 61 0 13) (edge 60 13 4)
    have u : Seq (t::edge 61 5 4::Γ) t := Seq.top
    exact eqMove (j.weak.weak.mp u.first) u.second (by decide)
  have q := Seq.gen 4 (Seq.pair b (f.mp e)) (fresh (by decide))
  have y := Seq.gen 5 q.intro (fresh (by decide))
  exact Seq.gen 0 (Seq.gen 3 y.intro (fresh (by decide))) (fresh (by decide))

def complete (s u : Nat) := conj (laws s u) (conj (indexDomain u) (recurrence s u))

def derive : Rule input (complete 60 61) := by
  have h : Seq [input] input := Seq.top
  exact (Seq.pair h.second.second (Seq.pair indices eqn)).intro.proof

end LTF.UG3.Iterate
