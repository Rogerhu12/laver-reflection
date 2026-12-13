import LTF.UG3.Sample

/-! Bounds on images of indices, using the actual elementary comparison map.
    The comparison is only applied on the domain rank. -/
namespace LTF.UG3.Interpolation
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (F D gamma small j)
open Descent (edge)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def earlier (x y : Nat) := conj (mem x gamma) (edge F x y)
def inside := all small (all j (imp (earlier small j) (mem j 107)))
def imageBound := all small (all j (imp (earlier small j) (mem j 1)))

private def range := all small (all j (imp (EntryCanon.query 108 small j) (mem j 107)))

private def raw : Rule actual (conj range (agrees F 108)) := by
  have h : Seq [actual] actual := Seq.top
  have r : Seq [actual] range :=
    Alpha.convert h.first.second.second.second.first.first.second (by decide)
  exact (Seq.pair r h.second).intro.proof

def graphRange := all 119 (all 120 (imp (mem 119 D) (imp (edge F 119 120) (mem 120 107))))

def mapsInto : Rule actual graphRange := by
  let Γ := [edge F 119 120,mem 119 D,actual]
  have h : Seq Γ actual := Seq.top.weak.weak
  have u := (Seq.mp.liftTree raw).mp h
  have m : Seq Γ (imp (EntryCanon.query 108 119 120) (mem 120 107)) :=
    (u.first.inst 119 (by decide)).inst 120 (by decide)
  have b : Seq Γ (imp (mem 119 D) (all 105 (iff (edge F 119 105) (edge 108 119 105)))) :=
    u.second.inst 119 (by decide)
  have c : Seq Γ (iff (edge F 119 120) (edge 108 119 120)) :=
    (b.mp Seq.top.weak).inst 120 (by decide)
  have r : Seq Γ (iff (EntryCanon.query 108 119 120) (edge 108 119 120)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 119 (by decide)).inst 120 (by decide)
  have z := m.mp (r.second.mp (c.first.mp Seq.top))
  exact (Seq.gen 119 (Seq.gen 120 z.intro.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

private def restrict : Rule (conj indices (conj range (agrees F 108))) inside := by
  let p := conj indices (conj range (agrees F 108))
  let Γ := [earlier small j,p]
  have h : Seq Γ p := Seq.top.weak
  have e : Seq Γ (earlier small j) := Seq.top
  have a : Seq Γ (imp (mem small gamma) (mem small D)) := h.first.inst small (by decide)
  have b : Seq Γ (imp (mem small D) (all 105 (iff (edge F small 105) (edge 108 small 105)))) :=
    h.second.second.inst small (by decide)
  have c : Seq Γ (iff (edge F small j) (edge 108 small j)) :=
    (b.mp (a.mp e.first)).inst j (by decide)
  have read : Seq Γ (iff (EntryCanon.query 108 small j) (edge 108 small j)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst small (by decide)).inst j (by decide)
  have r := h.second.first.spec.spec.mp (read.second.mp (c.first.mp e.second))
  exact (Seq.gen small (Seq.gen j r.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def onIndices : Rule opened inside := by
  have h : Seq [opened] opened := Seq.top
  have c := (Seq.mp.liftTree ticketCarrier).mp h.first
  have a : Seq [opened] layered := c.first.first.first.first
  have d : Seq [opened] actual := h.second.second.first.second.second.second.first
  exact ((Seq.mp.liftTree restrict).mp (Seq.pair ((Seq.mp.liftTree below).mp a)
    ((Seq.mp.liftTree raw).mp d))).intro.proof

def allImages := all small (imp (mem small gamma) (ex j (conj (edge F small j) (mem j 107))))

private def imageExists : Rule (conj indices (conj Square.onDomain inside)) allImages := by
  let p := conj indices (conj Square.onDomain inside)
  let Γ := [mem small gamma,p]
  have h : Seq Γ p := Seq.top.weak
  have x : Seq Γ (mem small gamma) := Seq.top
  have k : Seq Γ (imp (mem small gamma) (mem small D)) := h.first.inst small (by decide)
  have e : Seq Γ (imp (mem small D) (ex 123 (edge F small 123))) :=
    h.second.first.inst small (by decide)
  have y : Seq Γ (ex j (edge F small j)) := Alpha.convert (e.mp (k.mp x)) (by decide)
  have v : Seq Γ (ex j (conj (edge F small j) (mem j 107))) := by
    apply Seq.obtainEx y _ (fresh (by decide)) (by decide)
    exact Seq.witness j (Seq.pair Seq.top
      (h.second.second.spec.spec.weak.mp (Seq.pair x.weak Seq.top)))
  exact (Seq.gen small v.intro (fresh (by decide))).intro.proof

/-- The quantitative step still needs ordinal images to pass from
    membership of the rank stage in slot 107 to membership in slot 1. -/
def atEveryIndex : Rule opened allImages := by
  have h : Seq [opened] opened := Seq.top
  have c := (Seq.mp.liftTree ticketCarrier).mp h.first
  have a : Seq [opened] layered := c.first.first.first.first
  have t : Seq [opened] Square.onDomain := h.second.second.first.second.second.second.second.second
  exact ((Seq.mp.liftTree imageExists).mp (Seq.pair ((Seq.mp.liftTree below).mp a)
    (Seq.pair t ((Seq.mp.liftTree onIndices).mp h)))).intro.proof

end LTF.UG3.Interpolation
