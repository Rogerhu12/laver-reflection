import LTF.C.IterationLeast
import LTF.C.IterationFiltered

namespace LTF.C.Hilbert.C2.Geometry.Iteration.Closure
open Formula Ordered
open EntryCanon (query)
open Descent (edge)
open Stage (g elt)
open Statement (inductiveAtZero)
set_option maxRecDepth 8192

private theorem freshClosure {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

open Least (closedAt forced typed)
def source := conj (elt g) (conj (onAt 22) Least.present)

def range : Rule Least.present (rangeAt 55) := by
  have h : Seq [Least.present] Least.present := Seq.top
  have k := Seq.gen 111 (Seq.intro (h.spec.spec.first.weak.mp Seq.top).first) (freshClosure (by decide +kernel))
  let p := all 110 (all 111 (imp (edge 55 110 111) (typed 110 111)))
  have t : Seq [Least.present] p := Seq.gen 110 k (freshClosure (by decide +kernel))
  exact (Alpha.convert t (q:=rangeAt 55) (by decide +kernel)).intro.proof

private def startEdge : Rule source (baseAt 55) := by
  let Γ := [vacuous 4,source]
  have h : Seq Γ source := Seq.top.weak
  have d : Seq Γ (iff (edge 55 4 g) (Least.link 4 g)) :=
    (h.second.second.inst 4 (by decide)).inst g (by decide)
  have n : Seq Γ (inductiveAtZero.change 0 4) := (Seq.mp.liftTree Induction.natBase).spec.mp Seq.top
  have p : Seq (closedAt 105::Γ) (closedAt 105) := Seq.top
  have a := Seq.gen 105 (p.first.spec.mp Seq.top.weak).intro (freshClosure (by decide +kernel))
  have b := d.second.mp (Seq.pair (Seq.pair n h.first) a)
  exact (Seq.gen 4 b.intro (freshClosure (by decide +kernel))).intro.proof

private def nextCtx := [edge 22 13 15,edge 55 4 13,succAt 4 5,source]
private def nextEdge : Seq nextCtx (edge 55 5 15) := by
  have h : Seq nextCtx source := Seq.top.weak.weak.weak
  have s : Seq nextCtx (succAt 4 5) := Seq.top.weak.weak
  have d : Seq nextCtx (iff (edge 55 4 13) (Least.link 4 13)) :=
    (h.second.second.inst 4 (by decide)).inst 13 (by decide)
  have e : Seq nextCtx (iff (edge 55 5 15) (Least.link 5 15)) :=
    (h.second.second.inst 5 (by decide)).inst 15 (by decide)
  have a := d.first.mp Seq.top.weak
  have n := ((Seq.mp.liftTree Induction.natStep).spec.mp a.first.first).spec.mp s
  have m := (h.second.first.spec.mp a.first.second).spec.mp Seq.top
  have p : Seq (closedAt 105::nextCtx) (closedAt 105) := Seq.top
  have t := (p.second.spec.spec.mp s.weak).spec.mp (a.second.spec.weak.mp p)
  have u := Seq.gen 105 (t.spec.mp Seq.top.weak).intro (freshClosure (by decide +kernel))
  exact e.second.mp (Seq.pair (Seq.pair n m) u)

def closedQ : Rule source (closedAt 55) := by
  have t : Seq [source] (baseAt 55) := ⟨startEdge⟩
  have a := Seq.gen 15 nextEdge.intro (freshClosure (by decide +kernel))
  have b := Seq.gen 13 a.intro (freshClosure (by decide +kernel))
  have d := Seq.gen 5 b.intro (freshClosure (by decide +kernel))
  exact (Seq.pair t (Seq.gen 4 d (freshClosure (by decide +kernel)))).intro.proof

private def secondGraph := conj (closedAt 55) Filtered.present
private def secondBase : Rule secondGraph (baseAt 106) := by
  let Γ := [vacuous 4,secondGraph]
  have h : Seq Γ secondGraph := Seq.top.weak
  have d : Seq Γ (iff (edge 106 4 g) (Filtered.link 4 g)) :=
    (h.second.inst 4 (by decide)).inst g (by decide)
  have u : Seq Γ (first 4 g) := Seq.pair Seq.top (Seq.ax (.refl g))
  have v := d.second.mp (Seq.pair (h.first.first.spec.mp Seq.top)
    (Seq.intro (Seq.boom u.weak Seq.top)))
  exact (Seq.gen 4 v.intro (freshClosure (by decide +kernel))).intro.proof

private def prevCtx := [edge 22 13 15,edge 106 4 13,succAt 4 5,secondGraph]
private def secondEdge : Seq prevCtx (edge 106 5 15) := by
  have h : Seq prevCtx secondGraph := Seq.top.weak.weak.weak
  have s : Seq prevCtx (succAt 4 5) := Seq.top.weak.weak
  have d : Seq prevCtx (iff (edge 106 4 13) (Filtered.link 4 13)) :=
    (h.second.inst 4 (by decide)).inst 13 (by decide)
  have e : Seq prevCtx (iff (edge 106 5 15) (Filtered.link 5 15)) :=
    (h.second.inst 5 (by decide)).inst 15 (by decide)
  have x := (d.first.mp Seq.top.weak).first
  have r : Seq prevCtx (edge 22 13 15) := Seq.top
  have y := ((h.first.second.spec.spec.mp s).spec.mp x).spec.mp r
  have z : Seq prevCtx (step 55 22 5 15) :=
    Alpha.convert (Seq.witness 4 (Seq.witness 13 (Seq.pair s (Seq.pair x r)))) (by decide +kernel)
  exact e.second.mp (Seq.pair y (Seq.intro z.weak))

private def secondClosed : Rule secondGraph (closedAt 106) := by
  have t : Seq [secondGraph] (baseAt 106) := ⟨secondBase⟩
  have a := Seq.gen 15 secondEdge.intro (freshClosure (by decide +kernel))
  have b := Seq.gen 13 a.intro (freshClosure (by decide +kernel))
  have d := Seq.gen 5 b.intro (freshClosure (by decide +kernel))
  exact (Seq.pair t (Seq.gen 4 d (freshClosure (by decide +kernel)))).intro.proof

private def consequence : Rule Least.present (imp secondGraph (unfoldAt 55 22)) := by
  let Γ := [edge 55 103 104,secondGraph,Least.present]
  have h : Seq Γ Least.present := Seq.top.weak.weak
  have s : Seq Γ secondGraph := Seq.top.weak
  have d : Seq Γ (iff (edge 55 103 104) (Least.link 103 104)) :=
    (h.inst 103 (by decide)).inst 104 (by decide)
  have e : Seq Γ (iff (edge 106 103 104) (Filtered.link 103 104)) :=
    (s.second.inst 103 (by decide)).inst 104 (by decide)
  have a : Seq Γ (imp (closedAt 106) (edge 106 103 104)) :=
    (d.first.mp Seq.top).second.inst 106 (by decide)
  have u := e.first.mp (a.mp ((Seq.mp.liftTree secondClosed).mp s))
  have b := Seq.gen 104 u.second.intro (freshClosure (by decide +kernel))
  exact (Seq.gen 103 b (freshClosure (by decide +kernel))).intro.intro.proof

def unfoldQ : Rule source (imp Least.naturalSet (unfoldAt 55 22)) := by
  let Γ := [Least.naturalSet,source]
  have h : Seq Γ source := Seq.top.weak
  have c := (Seq.mp.liftTree closedQ).mp h
  have r := (Seq.mp.liftTree range).mp h.second.second
  have m := (Seq.mp.liftTree Filtered.build).mp (Seq.pair (Seq.top : Seq Γ Least.naturalSet) r)
  have f := (Seq.mp.liftTree consequence).mp h.second.second
  have x : Seq Γ (unfoldAt 55 22) := by
    apply Seq.obtainEx m _ (freshClosure (by decide +kernel)) (by decide)
    exact f.weak.mp (Seq.pair c.weak Seq.top)
  exact x.intro.intro.proof

#print axioms closedQ
#print axioms unfoldQ
end LTF.C.Hilbert.C2.Geometry.Iteration.Closure
