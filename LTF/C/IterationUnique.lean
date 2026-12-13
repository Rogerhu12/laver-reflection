import LTF.C.IterationDefs

namespace LTF.C.Hilbert.C2.Geometry.Iteration
open Formula
open Descent (edge)
open Stage (elt)
set_option maxRecDepth 8192

def recurrenceData := conj initialQ (conj (backAt 55 22)
  (conj (forwardAt 55 22) (conj (rangeAt 55) (uniqueAt 22))))

def sameValue (i : Nat) := all 14 (all 15 (imp (edge 55 i 14)
  (imp (edge 55 i 15) (eq 14 15))))

private theorem recFresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def initialUnique : Rule recurrenceData (Induction.base (sameValue 0)) := by
  let Γ := [edge 55 4 15,edge 55 4 14,vacuous 4,recurrenceData]
  have h : Seq Γ recurrenceData := Seq.top.weak.weak.weak
  have u := (h.first.spec.mp Seq.top.weak.weak).second
  have a := (u.inst 14 (by decide)).mp Seq.top.weak
  have b := u.spec.mp Seq.top
  have n : Seq (neg (eq 14 15)::Γ) (neg (eq 14 15)) := Seq.top
  have e : Seq Γ (eq 14 15) := Seq.raa a.weak (eqMove b.weak n (by decide))
  have d := Seq.gen 15 e.intro.intro (recFresh (by decide +kernel))
  have v := Seq.gen 14 d (recFresh (by decide +kernel))
  exact (Seq.gen 4 v.intro (recFresh (by decide +kernel))).intro.proof

private def prev (x y : Nat) := conj (edge 55 4 x) (edge 22 x y)
private def succCtx := [edge 55 5 15,edge 55 5 14,succAt 4 5,sameValue 4,recurrenceData]

private def compareValues : Seq (prev 16 15::prev 13 14::succCtx) (eq 14 15) := by
  let Γ := prev 16 15::prev 13 14::succCtx
  have b : Seq Γ (prev 16 15) := Seq.top
  have a : Seq Γ (prev 13 14) := Seq.top.weak
  have i : Seq Γ (sameValue 4) := Seq.top.weak.weak.weak.weak.weak
  have h : Seq Γ recurrenceData := Seq.top.weak.weak.weak.weak.weak.weak
  have v : Seq Γ (imp (edge 55 4 16) (imp (edge 55 4 13) (eq 16 13))) :=
    (i.inst 16 (by decide)).inst 13 (by decide)
  have e := (v.mp b.first).mp a.first
  have t : Seq Γ (edge 22 13 15) := eqMove e b.second (by decide)
  have r := h.second.second.second
  have m : Seq Γ (elt 13) :=
    (((r.first.inst 4 (by decide)).inst 13 (by decide)).mp a.first).second
  exact (((r.second.spec.mp m).spec.spec.mp a.second).mp t)

private def stepUnique : Rule recurrenceData (Induction.step (sameValue 0)) := by
  have h : Seq succCtx recurrenceData := Seq.top.weak.weak.weak.weak
  have u := h.second.first.spec.spec.mp Seq.top.weak.weak
  have a : Seq succCtx (ex 13 (prev 13 14)) := (u.inst 14 (by decide)).mp Seq.top.weak
  have b : Seq succCtx (ex 16 (prev 16 15)) := Alpha.convert (u.spec.mp Seq.top) (by decide +kernel)
  have e : Seq succCtx (eq 14 15) := by
    apply Seq.obtainEx a _ (recFresh (by decide +kernel)) (by decide)
    exact Seq.obtainEx b.weak compareValues (recFresh (by decide +kernel)) (by decide)
  have d := Seq.gen 15 e.intro.intro (recFresh (by decide +kernel))
  have v := Seq.gen 14 d (recFresh (by decide +kernel))
  have w := Seq.gen 5 v.intro (recFresh (by decide +kernel))
  exact (Seq.gen 4 w.intro (recFresh (by decide +kernel))).intro.proof

def uniqueQ : Rule recurrenceData (Induction.result (sameValue 0)) := by
  have a : Seq [recurrenceData] (Induction.base (sameValue 0)) := ⟨initialUnique⟩
  have b : Seq [recurrenceData] (Induction.step (sameValue 0)) := ⟨stepUnique⟩
  have p := Induction.proof (sameValue 0) ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree p).mp a).mp b).intro.proof

private def recurrenceCtx := [succAt 0 5,edge 55 0 3,recurrenceData]
private def prior := conj (edge 55 0 13) (edge 22 13 4)

private def recoverEdge : Seq recurrenceCtx (imp (edge 55 5 4) (edge 22 3 4)) := by
  have h : Seq recurrenceCtx recurrenceData := Seq.top.weak.weak
  have q : Seq recurrenceCtx (edge 55 0 3) := Seq.top.weak
  have n := (h.second.second.second.first.spec.spec.mp q).first
  have u : Seq recurrenceCtx (sameValue 0) := ((Seq.mp.liftTree uniqueQ).mp h).spec.mp n
  have y : Seq recurrenceCtx (imp (edge 55 0 13) (imp (edge 55 0 3) (eq 13 3))) :=
    (u.inst 13 (by decide)).inst 3 (by decide)
  have t : Seq recurrenceCtx (imp (edge 55 5 4) (ex 13 prior)) :=
    (((h.second.first.inst 0 (by decide)).spec).mp Seq.top).inst 4 (by decide)
  apply Seq.intro
  apply Seq.obtainEx (t.weak.mp Seq.top) _ (recFresh (by decide +kernel)) (by decide)
  have b : Seq (prior::edge 55 5 4::recurrenceCtx) prior := Seq.top
  have v := (y.weak.weak.mp b.first).mp q.weak.weak
  exact eqMove v b.second (by decide)

def recurrence : Rule recurrenceData Orbit.recurrence := by
  have h : Seq recurrenceCtx recurrenceData := Seq.top.weak.weak
  have d := (h.second.second.first.inst 0 (by decide)).spec.mp Seq.top
  have f : Seq recurrenceCtx (imp (edge 22 3 4) (edge 55 5 4)) :=
    ((d.inst 3 (by decide)).mp Seq.top.weak).inst 4 (by decide)
  have t := Seq.gen 4 (Seq.pair recoverEdge f) (recFresh (by decide +kernel))
  have u := Seq.gen 5 t.intro (recFresh (by decide +kernel))
  have v := Seq.gen 3 u.intro (recFresh (by decide +kernel))
  exact (Seq.gen 0 v (recFresh (by decide +kernel))).intro.proof

#check uniqueQ
#print axioms uniqueQ
#check recurrence
#print axioms recurrence
end LTF.C.Hilbert.C2.Geometry.Iteration
