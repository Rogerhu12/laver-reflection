/- Adapted for the G14 column construction from LTF/UG3/Inheritance.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Adjunction
import LTF.UG2.Column.CofinalTruth

/-! Use gamma itself as a witness above the given ordinal in V_eta,
    then return through the elementary inclusion on that same parameter. -/
namespace LTF.UG2.Column.Cofinal
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D)
open Descent (edge)
set_option maxRecDepth 8192

private def targetData := ((conj OpenB.low OpenB.domainStage).change 1 90).change 3 91
private def target : Rule layered targetData := by
  let p := conj (OpenB.read (B.EmbeddingFormula.limit (90 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (90 : Fin 100) 91))
  have h : Seq [layered] layered := Seq.top
  have v : Seq [layered] p := Seq.pair h.second.first.second.second h.second.second.second.first
  exact ((Seq.mp.liftTree (Alpha.sound 96 p targetData (by decide))).mp v).intro.proof

def parameters := conj (Endpoint.trans D)
  (conj (Endpoint.trans 91) (conj (mem 27 91) (tall 27)))

def readLevels : Rule layered parameters := by
  have h : Seq [layered] layered := Seq.top
  have t := (Seq.mp.liftTree target).mp h
  have a : Seq [layered] (imp Square.rankData (Endpoint.trans D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst D (by decide)
  have b : Seq [layered] (imp targetData (Endpoint.trans 91)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 90
      (by decide)).inst 91 (by decide)
  have c : Seq [layered] (imp targetData (all 34 (imp (mem 34 90) (mem 34 91)))) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize D Interpolation.onLevel))).inst 90
      (by decide)).inst 91 (by decide)
  have s : Seq [layered] (imp (mem 27 90) (mem 27 91)) := (c.mp t).inst 27 (by decide)
  have m : Seq [layered] (mem 27 90) :=
    h.first.second.second.second.second.second.second.second.second.first
  have k := h.second.first.first
  have f : Seq [layered] (RankHeight.ordinal 27) :=
    Alpha.convert (Seq.pair k.first.first k.first.second.first) (by decide)
  have y : Seq [layered] (unbounded 27) := Alpha.convert k.second.second (by decide)
  exact (Seq.pair (a.mp ((Seq.mp.liftTree Square.fromLayered).mp h))
    (Seq.pair (b.mp t) (Seq.pair (s.mp m) (Seq.pair f y)))).intro.proof

private def premise := conj parameters (conj Interpolation.indices
  (conj identity (all 102 (agreement 92 D 91))))

private def inTarget : Rule parameters (imp (mem 102 27) (sentence 91 102)) := by
  let Γ := [mem 102 27,parameters]
  have h : Seq Γ parameters := Seq.top.weak
  have a : Seq Γ (imp (Endpoint.trans 91) (imp (plain 91 102) (sentence 91 102))) :=
    ((Seq.mp.liftTree (.generalize 3 (.generalize 32 pack))).inst 91 (by decide)).inst
      102 (by decide)
  have v : Seq Γ (plain 91 102) := by
    let n := all 31 (neg (conj (mem 31 91) (conj (mem 102 31) (tall 31))))
    have k : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair h.second.second.first
      (Seq.pair (Seq.top : Seq Γ (mem 102 27)) h.second.second.second)).weak (k.inst 27 (by decide))
  exact ((a.mp h.second.first).mp v).intro.intro.proof

private def back : Rule premise internal := by
  let Γ := [mem 102 27,premise]
  have h : Seq Γ premise := Seq.top.weak
  have x : Seq Γ (imp (mem 102 27) (mem 102 D)) := h.second.first.inst 102 (by decide)
  have y : Seq Γ (imp (mem 102 D) (edge 92 102 102)) := h.second.second.first.second.inst 102 (by decide)
  have e : Seq Γ (iff (EntryCanon.query 92 102 102) (edge 92 102 102)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 92 (by decide)).inst 102 (by decide)).inst 102 (by decide)
  have t := ((Seq.mp.liftTree inTarget).mp h.first).mp Seq.top
  have s := (h.second.second.second.spec.mp (e.second.mp (y.mp (x.mp Seq.top)))).mp t
  have a : Seq Γ (imp (Endpoint.trans D) (imp (sentence D 102) (plain D 102))) :=
    ((Seq.mp.liftTree (.generalize 3 (.generalize 32 unpack))).inst D (by decide)).inst
      102 (by decide)
  have v : Seq Γ (ex 116 witness) := Alpha.convert ((a.mp h.first.first).mp s) (by decide)
  exact (Seq.gen 102 v.intro (LTF.U1.Junk.clearSlots (by decide))).intro.proof

def derive : Rule frame Interpolation.cofinal := by
  have h : Seq [frame] frame := Seq.top
  have l := h.first.first
  have a := (Seq.mp.liftTree readLevels).mp l
  have b := (Seq.mp.liftTree Interpolation.below).mp l
  have c := Seq.gen 102 ((Seq.mp.liftTree comparison).mp h.second.first) (LTF.U1.Junk.clearSlots (by decide +kernel))
  have w := (Seq.mp.liftTree back).mp (Seq.pair a (Seq.pair b (Seq.pair h.first.second.first c)))
  exact (((Seq.mp.liftTree read).mp l).mp w).intro.proof

end LTF.UG2.Column.Cofinal
