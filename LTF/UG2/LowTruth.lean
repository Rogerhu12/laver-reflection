import LTF.UG2.LocalNames
import LTF.UG2.LowScope
import LTF.UG2.Stable

/-! G14. Restriction preserves elementarity at all internal arities.
The given graph has the required exact domain and target. Agreement
and functionality concern the same restriction throughout. -/
namespace LTF.UG2.LowProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (valid layered)
open Height (D)
open EntryCanon (query)
open Descent (edge)
open Relation (fresh)
set_option maxRecDepth 24576
set_option maxHeartbeats 30000000

private def entries : Rule (Small.agreesAt 68 108 74) (Arity.agreesOn 74 108 68) := by
  let p := Small.agreesAt 68 108 74
  let Γ := [mem 37 68,p]
  have h : Seq Γ p := Seq.top.weak
  have s : Seq Γ (imp (mem 37 68) (all 105 (iff (edge 108 37 105) (edge 74 37 105)))) :=
    h.inst 37 (by decide)
  have e : Seq Γ (iff (edge 108 37 38) (edge 74 37 38)) :=
    (s.mp Seq.top).inst 38 (by decide)
  have f := Tree.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))
  have a : Seq Γ (iff (query 108 37 38) (edge 108 37 38)) :=
    (((Seq.mp.liftTree f).inst 108 (by decide)).inst 37 (by decide)).inst 38 (by decide)
  have b : Seq Γ (iff (query 74 37 38) (edge 74 37 38)) :=
    (((Seq.mp.liftTree f).inst 74 (by decide)).inst 37 (by decide)).inst 38 (by decide)
  have l := Seq.intro (a.second.weak.mp (e.second.weak.mp (b.first.weak.mp Seq.top)))
  have r := Seq.intro (b.second.weak.mp (e.first.weak.mp (a.first.weak.mp Seq.top)))
  have u := Seq.gen 38 (Seq.pair l r) (fresh (by decide))
  exact (Seq.gen 37 u.intro (fresh (by decide))).intro.proof

private def big : Rule (valid 108 106) (Endpoint.trans 107) := by
  have d : Seq [valid 108 106] (imp (valid 108 106) (Stable.closed 107)) :=
    (Seq.mp.liftTree (.generalize 73 Stable.target)).inst 108 (by decide +kernel)
  exact (d.mp Seq.top).first.intro.proof

private def localData : Rule layered (imp (valid 108 106)
    (imp sourceCut (imp (restriction 108 68 73 74) localEvidence))) := by
  let Γ := [restriction 108 68 73 74,sourceCut,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak
  have t : Seq Γ (restriction 108 68 73 74) := Seq.top
  have s := (((Seq.mp.liftTree scope).mp h).mp v).mp Seq.top.weak
  have d : Seq Γ (imp (mem 68 D) (all 41 (imp (mem 41 68) (mem 41 D)))) :=
    ((Seq.mp.liftTree Stable.domain).mp h).first.inst 68 (by decide)
  have e : Seq Γ (imp (mem 73 107) (all 41 (imp (mem 41 73) (mem 41 107)))) :=
    ((Seq.mp.liftTree big).mp v).inst 73 (by decide)
  have a : Seq Γ (all 37 (imp (mem 37 68) (mem 37 D))) :=
    Alpha.convert (d.mp s.first.second) (by decide)
  have b : Seq Γ (all 37 (imp (mem 37 73) (mem 37 107))) :=
    Alpha.convert (e.mp s.second.second.second) (by decide)
  have k := Seq.pair t.second.first ((Seq.mp.liftTree entries).mp t.first)
  have q : Seq Γ localEvidence := Seq.pair v.second.second.second.first
    (Seq.pair (Seq.pair s.first.second a) (Seq.pair b (Seq.pair s.second.first.second
      (Seq.pair k t.second))))
  exact q.intro.intro.intro.intro.proof

def truth : Rule layered (imp (valid 108 106) restrictionTruth) := by
  let r := restriction 108 68 73 74
  let Γ := [r,Small.truthOn 68,Small.level 70 73,sourceCut,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak.weak.weak
  have c : Seq Γ sourceCut := Seq.top.weak.weak.weak
  have a := ((((Seq.mp.liftTree localData).mp h).mp v).mp c).mp Seq.top
  have z := (Seq.mp.liftTree compareLevels).mp a
  have f := Seq.gen 74 z.intro.intro.intro.intro (fresh (by decide +kernel))
  have g := Seq.gen 70 (Seq.gen 73 f (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 64 (Seq.gen 68 g (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.intro.proof

end LTF.UG2.LowProof