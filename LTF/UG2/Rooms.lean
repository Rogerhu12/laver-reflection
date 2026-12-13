import LTF.UG2.Room
import LTF.UG2.AbsStages
import LTF.UG2.Column
import LTF.UG2.AbsOuter
import LTF.UG2.Canonical
import LTF.UG2.CertificateWitness

/-! G14. Verify the two ambient ranks from the chosen levels. For the
image, gamma is strictly below the image of the small cutoff. This is
where the nonidentity hypothesis guarantees that the original domain
itself belongs to the target. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Ordered (op)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel ident together negative arrow equiv bounded boundedEx)
open Small (witnessRel obtainRel)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
open Geometry (layered)
open Height (D F i small)
open Descent (edge)
open OpenB (low domainStage)

private def base := conj low domainStage
private def hierarchy : Rule base (conj (space 3) (stages 3)) :=
  LTF.U1.both provide allStages

private def rename {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (hp : p.bound ≤ 512) (hq : q.bound ≤ 512)
    (e : Canonical.check 512 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Canonical.verified p q hp hq e)).mp h

def bigRoom : Rule layered (room 91) := by
  have h : Seq [layered] layered := Seq.top
  have a := Seq.pair h.second.first.second.second h.second.second.second.first
  have x : Seq [layered] ((base.change 1 90).change 3 91) :=
    rename a (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have k : Seq [layered] (imp ((base.change 1 90).change 3 91)
      (conj (space 91) (stages 91))) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 hierarchy))).inst 90
      (by decide +kernel)).inst 91 (by decide +kernel)
  have b := k.mp x
  exact (Seq.pair b.first (Seq.pair b.second h.second.second.second.second.first)).intro.proof

private def imageBounds : Rule Small.actual (conj (space 290) (stages 290)) := by
  have h : Seq [Small.actual] Small.actual := Seq.top
  have t := Seq.pair h.first.second.first h.first.second.second.first
  have x : Seq [Small.actual] (base.change 3 290) :=
    rename t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have k : Seq [Small.actual] (imp (base.change 3 290) (conj (space 290) (stages 290))) :=
    (Seq.mp.liftTree (.generalize 3 hierarchy)).inst 290 (by decide +kernel)
  exact (k.mp x).intro.proof

private def imageIndex : Rule Small.actual (imp (mem 116 D) (imp (edge F 116 i) (mem i 290))) := by
  let Γ := [edge F 116 i,mem 116 D,Small.actual]
  have h : Seq Γ Small.actual := Seq.top.weak.weak
  have f : Seq Γ (AtomicClause.maps 108 D 290) :=
    rename h.first.second.second.second.first.first
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a := (h.second.inst 116 (by decide)).mp Seq.top.weak
  have e := (a.inst i (by decide)).first.mp Seq.top
  have c : Seq Γ (iff (query 108 116 i) (edge 108 116 i)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21
      (.generalize 22 EntryCanon.canonical)))).inst 108 (by decide)).inst 116
        (by decide)).inst i (by decide)
  have q := ((f.second.inst 116 (by decide)).inst i (by decide)).mp (c.second.mp e)
  exact q.intro.intro.intro.proof

def imageRoom : Rule layered (imp Column.sample (room 290)) := by
  let Γ := [Column.sample,layered]
  have h : Seq Γ layered := Seq.top.weak
  have a : Seq Γ Column.sample := Seq.top
  have t : Seq Γ Small.actual := a.second.first
  have b := (Seq.mp.liftTree imageBounds).mp t
  have k := a.second.second.second.second.second.second
  have y := (((Seq.mp.liftTree imageIndex).mp t).mp a.second.second.first.first).mp k.first
  have z := (((b.first.first.first.inst i (by decide)).mp y).inst 27 (by decide)).mp k.second.second
  have d : Seq Γ (Small.rank 27 30) :=
    rename h.second.second.first (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have w := (((b.second.inst 27 (by decide +kernel)).inst D (by decide +kernel)).mp z).mp d
  exact (Seq.pair b.first (Seq.pair b.second w)).intro.intro.proof

def smallOrdinal : Rule layered (imp (Small.inside D) (Small.ordinal small)) := by
  let Γ := [Small.inside D,layered]
  have h : Seq Γ layered := Seq.top.weak
  have v : Seq Γ (Small.inside D) := Seq.top
  have k : Seq Γ (imp Square.rankData (space D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 provide))).inst 27 (by decide +kernel)).inst
      D (by decide +kernel)
  have a := k.mp ((Seq.mp.liftTree Square.fromLayered).mp h)
  have b : Seq Γ (imp (space D) (imp (mem small D)
      (iff (Small.ordinal small) (rel D (Small.ordinal small))))) :=
    ((Seq.mp.liftTree (.generalize 250 (.generalize 36 ordinalRead))).inst D
      (by decide +kernel)).inst small (by decide +kernel)
  exact (((b.mp a).mp v.first).second.mp v.second.second.second.first).intro.intro.proof

end LTF.UG2.Absolute
