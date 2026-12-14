import LTF.UG2.AbsComparison
import LTF.UG2.CertificateWitness

/-! G14. Compare the complete local certificate with its
relativization. The parameter order follows the two sets of slots
used by the elementary-image tests. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Ordered (op)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel ident together negative arrow equiv bounded boundedEx)
open Small (witnessRel obtainRel)

set_option maxRecDepth 16384
open Height (D F V j i K small)
open Geometry (layered)

def parameters (u a b c d e : Nat) := conj (mem a u) (conj (mem b u)
  (conj (mem c u) (conj (mem d u) (mem e u))))
def targets (u : Nat) := parameters u i V j K Height.B
def starts (u : Nat) := parameters u 116 117 small 119 118

def highRead : Rule model (imp (targets 250) (reads Small.high)) := by
  let Γ := [targets 250,model]
  have h : Seq Γ model := Seq.top.weak
  have d : Seq Γ (targets 250) := Seq.top
  have m := h.first.first
  have g := d.second.second.second
  have f : Seq Γ (imp region (imp (here i) (imp (here V) (reads (Small.level 35 40))))) :=
    ((Seq.mp.liftTree (.generalize 64 (.generalize 68 level))).inst i (by decide +kernel)).inst
      V (by decide +kernel)
  have l := ((f.mp m).mp d.first).mp d.second.first
  have o := ((Seq.mp.liftTree ordinalRead).mp m).mp d.second.second.first
  have c := ((((Seq.mp.liftTree coverRead).mp m).mp d.first).mp d.second.second.first).mp g.first
  have k := (((Seq.mp.liftTree cutsRead).mp m).mp d.first).mp g.first
  have a := ((Seq.mp.liftTree comparisonsRead).mp h).mp (Seq.pair d.first g.first)
  have w := ((((Seq.mp.liftTree describeRead).mp m).mp d.second.first).mp g.second).mp g.first
  exact (together l (together o (together c (together k (together a w))))).intro.intro.proof

private def generalizedHigh :=
  Seq.mp.liftTree (Δ := [])
    (.generalize 35 (.generalize 40 (.generalize 36 (.generalize 39 (.generalize 33 highRead)))))

/-- Check each capture-free renaming separately before identifying the
result with the lower certificate. -/
private def lowOrdinal := generalizedHigh.inst 116 (by decide +kernel)
private def lowLevel := lowOrdinal.inst 117 (by decide +kernel)
private def lowBound := lowLevel.inst small (by decide +kernel)
private def lowMap := lowBound.inst 119 (by decide +kernel)
private def lowTrace := lowMap.inst 118 (by decide +kernel)

def lowRead : Rule model (imp (starts 250) (reads Small.low)) :=
  lowTrace.proof

private def readLow : Rule raw (imp (starts 250) (reads Small.low)) :=
  LTF.U1.cut enrich lowRead
private def readHigh : Rule raw (imp (targets 250) (reads Small.high)) :=
  LTF.U1.cut enrich highRead

def fromLarge : Rule (raw.change 250 91)
    (imp (starts 91) (iff Small.low (rel 91 Small.low))) := by
  have d : Seq [] (imp (raw.change 250 91)
      (imp (starts 91) (iff Small.low (rel 91 Small.low)))) :=
    (Seq.mp.liftTree (.generalize 250 readLow)).inst 91 (by decide +kernel)
  exact d.proof

def atImage : Rule (raw.change 250 290)
    (imp (targets 290) (iff Small.high (rel 290 Small.high))) := by
  have d : Seq [] (imp (raw.change 250 290)
      (imp (targets 290) (iff Small.high (rel 290 Small.high)))) :=
    (Seq.mp.liftTree (.generalize 250 readHigh)).inst 290 (by decide +kernel)
  exact d.proof

end LTF.UG2.Absolute
