import LTF.UG1.RelCollect

/-! The separated set satisfies all five mixed clauses. Specializing
the fixed-point construction gives Tarski relations for both domains. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Truth
open RelSyntax (grammar grammarSmall indexed atom atomRule three denial arrow universal chainRead)

private def args := [Tuple.maps 47 100 30,law,context]
private def forms : Seq args (grammar 100 101) := by
  have h : Seq args context := Seq.top.weak.weak
  exact (Seq.mp.liftTree grammarSmall).mp h.first.second

private def deriveAt (k : Kind) :
    Seq args (imp (mem 56 101) (imp (shape k 56 54 55) (iff (query 88 56 47) (literal k 47 54 55)))) := by
  have h : Seq args context := Seq.top.weak.weak
  have d := (((Seq.mp.liftTree readAt).mp h.second).mp Seq.top.weak).mp Seq.top
  let Γ := shape k 56 54 55::mem 56 101::args
  have r : Seq Γ (iff (query 88 56 47) (value 56 47)) := d.weak.weak.mp Seq.top.weak
  exact (chainRead r ((Seq.mp.liftTree (interpret k)).mp Seq.top)).intro.intro

private def closeThree {p : Formula} (h : Seq args p) : Seq args (three p) :=
  Seq.gen 54 (Seq.gen 55 (Seq.gen 56 h (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

private def equalCase : Seq args (atomRule 47 100 88 0 (eq 45 46)) := by
  let Γ := indexed 100 0::args
  have h : Seq Γ (indexed 100 0) := Seq.top
  have g : Seq Γ (atom 100) := Seq.pair h.first
    (Seq.pair h.second.first (Seq.intro (Seq.boom h.second.second.weak Seq.top)))
  have m := forms.first.spec.spec.spec.weak.mp g
  exact closeThree (((deriveAt .equal).weak.mp m).mp h.second.second).intro

private def memberCase : Seq args (atomRule 47 100 88 1 (mem 45 46)) := by
  let Γ := indexed 100 1::args
  have h : Seq Γ (indexed 100 1) := Seq.top
  have g : Seq Γ (atom 100) := Seq.pair h.first
    (Seq.pair h.second.first (Seq.intro h.second.second.weak))
  have m := forms.first.spec.spec.spec.weak.mp g
  exact closeThree (((deriveAt .member).weak.mp m).mp h.second.second).intro

private def negativeCase : Seq args (negative 47 87 88) := by
  have h : Seq (denial 101::args) (denial 101) := Seq.top
  have m := forms.second.first.spec.spec.weak.mp h
  have z := ((deriveAt .negative).weak.mp m).mp h.second
  exact Seq.gen 54 (Seq.gen 56 z.intro (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))

private def arrowCase : Seq args (implication 47 86 87 88) := by
  have h : Seq (arrow 101::args) (arrow 101) := Seq.top
  have m := forms.second.second.first.spec.spec.spec.weak.mp h
  exact closeThree (((deriveAt .arrow).weak.mp m).mp h.second.second).intro

private def binderCase : Seq args (quantified 47 86 88) := by
  have h : Seq (universal 100 101::args) (universal 100 101) := Seq.top
  have m := forms.second.second.second.spec.spec.spec.weak.mp h
  exact closeThree (((deriveAt .binder).weak.mp m).mp h.second.second).intro

def supply : Supply := by
  have c : Seq args (clauses 47 86 87 88) :=
    Seq.pair equalCase (Seq.pair memberCase (Seq.pair negativeCase (Seq.pair arrowCase binderCase)))
  have t := Seq.gen 47 c.intro (clearSlots (by decide +kernel))
  have d : Seq [law,context] (step 86 87 88) := Seq.pair
    ((Seq.mp.liftTree cleanResult).mp Seq.top) t
  have z : Seq [context] (ex 88 (step 86 87 88)) :=
    Seq.obtainEx (Seq.mp.liftTree collect) (Seq.witness 88 d)
      (clearSlots (by decide +kernel)) (by decide +kernel)
  exact z.intro.proof

end Truth

def satisfaction : Satisfaction := Truth.bothTruth Truth.supply

/-- The remaining input is the exact value of the original graph at Vγ. -/
def fromStageImage (atStage : StageImage) : Rule restricted elementarity :=
  fromTruth atStage satisfaction

end LTF.UG1.Rel
