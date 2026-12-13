import LTF.C.GeometryOrbit

/-! Induction on the internal natural indices of Q. For the successor
step we first obtain an actual predecessor entry from the domain law.
The recurrence then identifies every candidate successor value with a
product on the carrier. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Stage (elt mul g)
open Descent (edge R)
open Orbit (Q)
open Statement (inductiveAtZero)

private theorem freshOrbit {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def onCarrierAt (i : Nat) := all 15 (imp (edge Q i 15) (elt 15))
private def predicate := onCarrierAt 0
private def laws := conj (elt g) (conj initialQ (conj Stage.total
  (conj (Stage.column g) (conj Orbit.indices Orbit.recurrence))))

private def base : Rule laws (Induction.base predicate) := by
  let Γ := [edge Q 4 15,vacuous 4,laws]
  have h : Seq Γ laws := Seq.top.weak.weak
  have e := (h.second.first.spec.mp Seq.top.weak).second.spec.mp Seq.top
  have y : Seq Γ (elt 15) :=
    ((Seq.ax (.classic (elt g) (elt 15))).mp
      ((Seq.ax (.eqChange 15 g (neg (elt 15)) (by decide))).mp e)).mp h.first
  have f := Seq.gen 15 y.intro (freshOrbit (by decide))
  exact (Seq.gen 4 f.intro (freshOrbit (by decide))).intro.proof

private def atStep : Rule laws (imp (onCarrierAt 4) (imp (succAt 4 5)
    (imp (edge Q 4 3) (imp (edge Q 5 15) (elt 15))))) := by
  let Γ := [edge Q 5 15,edge Q 4 3,succAt 4 5,onCarrierAt 4,laws]
  have a : Seq Γ (onCarrierAt 4) := Seq.top.weak.weak.weak
  have h : Seq Γ laws := Seq.top.weak.weak.weak.weak
  have r := h.second.second.second
  have x : Seq Γ (imp (edge Q 4 3) (elt 3)) := a.inst 3 (by decide)
  have c := x.mp Seq.top.weak
  have k : Seq Γ (imp (edge Q 4 3) (all 5 (imp (succAt 4 5)
      (all 4 (iff (edge Q 5 4) (edge R 3 4)))))) :=
    (r.second.second.inst 4 (by decide)).spec
  have w : Seq Γ (iff (edge Q 5 15) (edge R 3 15)) :=
    ((k.mp Seq.top.weak).spec.mp Seq.top.weak.weak).inst 15 (by decide)
  have m : Seq Γ (imp (elt 3) (all 43 (iff (edge R 3 43) (mul 3 g 43)))) :=
    r.first.inst 3 (by decide)
  have u : Seq Γ (iff (edge R 3 15) (mul 3 g 15)) := (m.mp c).inst 15 (by decide)
  have t := ((Seq.mp.liftTree Distribution.outputs).mp h.second.second.first).second
  have p : Seq Γ (imp (conj (elt 3) (elt g)) (all 49 (imp (mul 3 g 49) (elt 49)))) :=
    (t.inst 3 (by decide)).inst g (by decide)
  have q : Seq Γ (imp (mul 3 g 15) (elt 15)) := (p.mp (Seq.pair c h.first)).inst 15 (by decide)
  exact (q.mp (u.first.mp (w.first.mp Seq.top))).intro.intro.intro.intro.intro.proof

private def step : Rule laws (Induction.onNaturals predicate) := by
  let Γ := [succAt 4 5,onCarrierAt 4,inductiveAtZero.change 0 4,laws]
  have h : Seq Γ laws := Seq.top.weak.weak.weak
  have t : Seq Γ (iff (inductiveAtZero.change 0 4) (ex 3 (edge Q 4 3))) :=
    h.second.second.second.second.first.inst 4 (by decide)
  have d := (((Seq.mp.liftTree atStep).mp h).mp Seq.top.weak).mp Seq.top
  have x : Seq Γ (imp (edge Q 5 15) (elt 15)) :=
    Seq.obtainEx (t.first.mp Seq.top.weak.weak) (d.weak.mp Seq.top) (freshOrbit (by decide)) (by decide)
  have w := Seq.gen 15 x (freshOrbit (by decide))
  have u := Seq.gen 5 w.intro (freshOrbit (by decide))
  exact (Seq.gen 4 u.intro.intro (freshOrbit (by decide))).intro.proof

def typed : Rule laws ColumnSetup.typed := by
  let Γ := [edge Q 0 3,laws]
  have h : Seq Γ laws := Seq.top.weak
  have n := h.second.second.second.second.first.spec.second.mp (Seq.witness 3 Seq.top)
  have ok : Induction.Clear predicate := ⟨by decide,by decide,by decide,by decide⟩
  have i := ((Seq.mp.liftTree (Induction.guardedProof predicate ok)).mp
    ((Seq.mp.liftTree base).mp h)).mp ((Seq.mp.liftTree step).mp h)
  have k : Seq Γ (imp (edge Q 0 3) (elt 3)) := (i.spec.mp n).inst 3 (by decide)
  have u := Seq.gen 3 (k.mp Seq.top).intro (freshOrbit (by decide))
  exact (Seq.gen 0 u (freshOrbit (by decide))).intro.proof

def realized (generator : Rule carrierData (elt g)) : Rule leftGraphs Orbit.realized := by
  have h : Seq [leftGraphs] leftGraphs := Seq.top
  have r : Seq [leftGraphs] ready := h.first.first.first
  have c := r.first.first
  have e := (Seq.mp.liftTree generator).mp c
  have t := (Seq.mp.liftTree total).mp r
  have q := h.second.second.second
  have b : Seq [leftGraphs] laws := Seq.pair e (Seq.pair h.second.second.first
    (Seq.pair t (Seq.pair h.first.second.first (Seq.pair q.first q.second.second))))
  have a := (Seq.mp.liftTree cover).mp c
  exact (((Seq.mp.liftTree ColumnSetup.realized).mp a).mp ((Seq.mp.liftTree typed).mp b)).intro.proof

#check realized
#print axioms realized
end LTF.C.Hilbert.C2.Geometry
