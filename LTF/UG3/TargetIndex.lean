import LTF.UG3.RisingMap
import LTF.UG3.RightHeight

/-! The new index is a limit ordinal strictly below the height
of the target. Linearity is inherited from the target ordinal. -/
namespace LTF.UG3.Ascent
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Projection (fresh)
open RankHeight (ordinal)
set_option maxRecDepth 8192

def original := conj (mem 61 27) (conj (Narrow.level 61 62) images)
def limitAt (i : Fin 140) := OpenB.read (B.EmbeddingFormula.limit i)
def index := conj (mem 70 106) (conj (transitive 70) (limitAt 70))

def initial : Rule original (limits 61) := by
  have h : Seq [original] original := Seq.top
  have a : Seq [original] (limits 61) :=
    Alpha.convert h.second.first.first.second (by decide)
  exact a.intro.proof

private def inheritOrder : Rule (RankHeight.frame 106) (imp (mem 70 106) (RankHeight.linear 70)) := by
  let Γ := [mem 70 106,RankHeight.frame 106]
  have h : Seq Γ (RankHeight.frame 106) := Seq.top.weak
  have a : Seq Γ (imp (mem 70 106) (all 41 (imp (mem 41 70) (mem 41 106)))) :=
    h.first.inst 70 (by decide)
  have b : Seq Γ (imp (mem 34 70) (mem 34 106)) := (a.mp Seq.top).inst 34 (by decide)
  have c : Seq Γ (imp (mem 35 70) (mem 35 106)) := (a.mp Seq.top).inst 35 (by decide)
  let p := conj (mem 34 70) (mem 35 70)
  have v : Seq (p::Γ) p := Seq.top
  have z := h.second.spec.spec.weak.mp (Seq.pair (b.weak.mp v.first) (c.weak.mp v.second))
  have f := Seq.gen 35 z.intro (fresh (by decide))
  exact (Seq.gen 34 f (fresh (by decide))).intro.intro.proof

private def limitData := conj (conj (Endpoint.trans 70) (conj
  (all 64 (imp (mem 64 70) (Endpoint.trans 64))) (RankHeight.linear 70))) (limits 70)

def identify : Rule layered (imp (valid 108 106) (imp original (imp moved index))) := by
  let Γ := [moved,original,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak
  have o : Seq Γ original := Seq.top.weak
  have p : Seq Γ moved := Seq.top
  have d := (Seq.mp.liftTree Small.targetIndices).mp v
  have r := ((((Seq.mp.liftTree Small.imageOrdinal).mp h).mp v).mp o.first).mp o.second.second.first
  have t : Seq Γ (imp (mem 70 107) (imp (ordinal 70) (mem 70 106))) := d.second.inst 70 (by decide)
  have i := (t.mp p.first.first).mp r
  have l := ((Seq.mp.liftTree inheritOrder).mp d.first).mp i
  have m := (Seq.mp.liftTree Relative.targetModel).mp v
  have s : Seq Γ (imp (conj (Endpoint.trans 107) (mem 70 107))
      (iff (limits 70) (boundedLimit 107 70))) :=
    ((Seq.mp.liftTree absolute).inst 107 (by decide)).inst 70 (by decide)
  have f := (s.mp (Seq.pair m.first p.first.first)).second.mp p.second.second.second
  have w : Seq Γ limitData := Seq.pair (Seq.pair r.first (Seq.pair r.second l)) f
  have y := (Seq.mp.liftTree (Alpha.sound 64 limitData (limitAt 70) (by decide))).mp w
  have a : Seq Γ (transitive 70) := Alpha.convert r.first (by decide)
  exact (Seq.pair i (Seq.pair a y)).intro.intro.intro.intro.proof

end LTF.UG3.Ascent
