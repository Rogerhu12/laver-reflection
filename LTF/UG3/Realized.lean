import LTF.UG3.Basic

namespace LTF.UG3
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Descent (edge A H)
open Stage (elt g)
open Orbit (Q)
open LTF.C.Hilbert.Readout

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def facts := conj (elt g) (conj Stage.total (conj initialQ
  (conj (Stage.column g) Orbit.recurrence)))

/-- LeftGraph.total only uses uniqueness of the initial P entry. Rename
    that parameter to Q in the theorem before any P has been built. -/
private def fibers : Rule facts (Induction.result (LeftGraph.fiber 0)) := by
  have h : Seq [facts] facts := Seq.top
  have u : Seq [facts] (imp (LeftGraph.input.change Right.P Q)
      (Induction.result (LeftGraph.fiber 0))) :=
    (Seq.mp.liftTree (.generalize Right.P LeftGraph.total)).inst Q (by decide)
  have z : Seq [facts] (Stage.origin.change Right.P Q) := by
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    have a := h.second.second.first.spec.weak.mp (Seq.top : Seq [vacuous 4,facts] (vacuous 4))
    exact Seq.pair a.first (Seq.pair a.second a.second)
  exact (u.mp (Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair z h.second.second.second)))).intro.proof

private def typedInput := conj Orbit.indices (Induction.result (LeftGraph.fiber 0))

/-- Recover membership of an arbitrary entry, including when the index
    was given without an explicit natural-number hypothesis. -/
private def typed : Rule typedInput LeftGraph.typed := by
  let Γ := [edge Q 0 15,typedInput]
  have h : Seq Γ typedInput := Seq.top.weak
  have e : Seq Γ (edge Q 0 15) := Seq.top
  have w : Seq Γ (ex 3 (edge Q 0 3)) := by
    apply Seq.deny e.weak
    have a : Seq (all 3 (neg (edge Q 0 3))::Γ) (all 3 (neg (edge Q 0 3))) := Seq.top
    exact a.inst 15 (by decide)
  have t : Seq Γ (elt 15) := by
    apply Seq.obtainEx (h.second.spec.mp (h.first.spec.second.mp w)) _ (fresh (by decide)) (by decide)
    let Δ := LeftGraph.value 0 3 :: Γ
    have a : Seq Δ (LeftGraph.value 0 3) := Seq.top
    have i : Seq Δ (imp (edge Q 0 15) (eq 3 15)) := a.second.second.inst 15 (by decide)
    exact eqMove (i.mp e.weak) a.first rfl
  have u := Seq.gen 15 t.intro (fresh (by decide))
  have v : Seq [typedInput] (imp (edge Q 0 3) (elt 3)) := u.inst 3 (by decide)
  exact (Seq.gen 0 (Seq.gen 3 v (fresh (by decide))) (fresh (by decide))).intro.proof

private def realizeEntry : Rule (conj LeftGraph.typed Stage.covered) Orbit.realized := by
  let p := conj LeftGraph.typed Stage.covered
  have h : Seq [p] p := Seq.top
  have c : Seq [p] (imp (elt 3) (ex 0 (conj (mem 0 A) (edge H 3 0)))) :=
    h.second.inst 3 (by decide)
  have t : Seq [edge Q 0 3,p] (elt 3) := h.first.spec.spec.weak.mp Seq.top
  have u := Seq.gen 3 (c.weak.mp t).intro (fresh (by decide))
  exact (Seq.gen 0 u (fresh (by decide))).intro.proof

/-- G30 uses exactly the generator, coverage and totality fields G11,
    G12 and G16. Neither a return nor an upper input is required. -/
def realized (generator : Rule carrierData (elt g)) (cover : Rule carrierData Stage.covered)
    (total : Rule ready Stage.total) : Rule leftGraphs Orbit.realized := by
  have h : Seq [leftGraphs] leftGraphs := Seq.top
  have c := (Seq.mp.liftTree graphCarrier).mp h
  have g0 := (Seq.mp.liftTree generator).mp c
  have m := (Seq.mp.liftTree total).mp h.first.first.first
  have p := h.second.second
  have a : Seq [leftGraphs] facts := Seq.pair g0 (Seq.pair m
    (Seq.pair p.first (Seq.pair h.first.second.first p.second.second.second)))
  have f := (Seq.mp.liftTree fibers).mp a
  have t := (Seq.mp.liftTree typed).mp (Seq.pair p.second.first f)
  exact ((Seq.mp.liftTree realizeEntry).mp
    (Seq.pair t ((Seq.mp.liftTree cover).mp c))).intro.proof

end LTF.UG3
