import LTF.UG2.AbsPair

/-! Rectangles cover every ordering witness, including witnesses
with names different from those used by the graph entry. -/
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
open Restriction (unordered)

private def asOrdered : Rule (op 253 15 16) (Lift.ordered 253 15 16) := by
  let m := conj (unordered 17 15 15 19)
    (conj (unordered 18 15 16 19) (unordered 253 17 18 19))
  have h : Seq [m] m := Seq.top
  have a : Seq [m] (singleton 17 15 19) := by
    have u : Seq [mem 19 17,m] (imp (neg (eq 19 15)) (eq 19 15)) :=
      h.first.spec.first.weak.mp Seq.top
    have f : Seq [mem 19 17,m] (eq 19 15) := Seq.raa (u.weak.mp Seq.top) Seq.top
    have b : Seq [eq 19 15,m] (mem 19 17) :=
      h.first.spec.second.weak.mp (Seq.intro Seq.top.weak)
    exact Seq.gen 19 (Seq.pair f.intro b.intro) (fresh (by decide))
  have b := Seq.witness 17 (Seq.pair a (Seq.witness 18 h.second))
  have e : Seq [m] (Lift.ordered 253 15 16) := Alpha.convert b (by decide)
  exact (Height.unpack [17,18] e (by decide)).intro.proof

private def located : Rule (query 256 254 255) (imp (op 253 254 255) (mem 253 256)) := by
  let Γ := [op 253 254 255,query 256 254 255]
  have y : Seq Γ (query 256 254 255) := Seq.top.weak
  have a : Seq Γ (Lift.ordered 253 254 255) := by
    have q := (Seq.mp.liftTree (Δ := Γ) (.generalize 15 (.generalize 16 asOrdered)))
    exact ((q.inst 254 (by decide)).inst 255 (by decide)).mp Seq.top
  have k := (Seq.mp.liftTree (Δ := []) (.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))))
  have g : Seq [] (iff (query 256 254 255) (Descent.edge 256 254 255)) :=
    (((k.inst 256 (by decide)).inst 254 (by decide)).inst 255 (by decide))
  have d := (Seq.mp.liftTree g.proof).first.mp y
  have r : Seq Γ (imp (Descent.edge 256 254 255)
      (all 123 (imp (Lift.ordered 123 254 255) (mem 123 256)))) :=
    (((Seq.mp.liftTree (.generalize 30 (.generalize 15 (.generalize 16 Square.located)))).inst
      256 (by decide)).inst 254 (by decide)).inst 255 (by decide)
  exact (((r.mp d).inst 253 (by decide)).mp a).intro.intro.proof

def containsPair := (Seq.mp.liftTree (Δ := []) (.generalize 256 (.generalize 253 (.generalize 254 (.generalize 255 located)))))

private def recode : Rule (op 253 15 16)
    (imp (bothHere 15 16) (imp (Stable.closed 250) (here 253))) := by
  let Γ := [Stable.closed 250,bothHere 15 16,op 253 15 16]
  have h : Seq Γ (Stable.closed 250) := Seq.top
  have a : Seq Γ (Lift.ordered 253 15 16) := (Seq.mp.liftTree asOrdered).mp Seq.top.weak.weak
  have f := h.second.first.spec.spec.mp Seq.top.weak
  exact ((f.inst 253 (by decide)).mp a).intro.intro.intro.proof

def pairOut := (Seq.mp.liftTree (Δ := []) (.generalize 253 (.generalize 15 (.generalize 16 recode))))

end LTF.UG2.Absolute
