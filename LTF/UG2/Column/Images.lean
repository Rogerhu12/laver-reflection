/- Adapted for the G14 column construction from LTF/UG3/Images.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Sample

/-! Bounds on images of indices, using the actual elementary comparison map.
    The comparison is only applied on the domain rank. -/
namespace LTF.UG2.Column.Interpolation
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
  have c := (Seq.mp.liftTree getCarrier).mp h.first
  have a : Seq [opened] layered := c.first.first.first.first
  have d : Seq [opened] actual := h.second.second.first.second.second.second.first
  exact ((Seq.mp.liftTree restrict).mp (Seq.pair ((Seq.mp.liftTree below).mp a)
    ((Seq.mp.liftTree raw).mp d))).intro.proof

end LTF.UG2.Column.Interpolation
