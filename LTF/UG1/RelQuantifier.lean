import LTF.UG1.RelGuard

/-! Complete the guarded-quantifier case and use leastness to obtain a
common translation for every internal formula at the supplied length. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace RelSyntax

private def allArgs := conj (universal 100 101) (good 55)
private def ctx := [binderCode,arrowCode,guardCode,represents 55 58,allArgs,comparisonData]
private def hypotheses : Seq ctx comparisonData := Seq.top.weak.weak.weak.weak.weak
private def quantifiedArgs : Seq ctx allArgs := Seq.top.weak.weak.weak.weak
private def originalBody : Seq ctx (represents 55 58) := Seq.top.weak.weak.weak

private def guardsHere : Seq ctx guards := by
  have a := hypotheses.second.second.first
  have k : Seq ctx (succMember 54) := a.inst 54 (by decide +kernel)
  have i := k.second.mp (Seq.intro (Seq.boom quantifiedArgs.first.first.weak Seq.top))
  have j := (Seq.mp.liftTree newIndex).mp a
  have p : Seq ctx guardPremise := Seq.pair i (Seq.pair j Seq.top.weak.weak)
  have lang := grammarHere hypotheses
  have g : Seq ctx (imp (conj (mem 54 70) (conj (mem 100 70)
      (imp (neg (binary 0 59 54 100)) guardCode))) (mem 59 71)) :=
    (lang.first.spec.inst 100 (by decide +kernel)).inst 59 (by decide +kernel)
  have m := g.mp (Seq.pair i (Seq.pair j (Seq.intro p.second.second.weak)))
  have q : Seq ctx arrowPremise := Seq.pair m (Seq.pair originalBody.first Seq.top.weak)
  have u : Seq ctx (imp arrowPremise (mem 60 71)) :=
    ((lang.second.second.first.inst 59 (by decide +kernel)).inst 58 (by decide +kernel)).inst 60 (by decide +kernel)
  exact Seq.pair p (Seq.pair q (Seq.pair i (Seq.pair (u.mp q) Seq.top)))

private def allLeft : Seq ctx (leftAt 56 57) := by
  let Γ := validPair 104 74 30 84::ctx
  have p : Seq Γ (validPair 104 74 30 84) := Seq.top
  have h := hypotheses
  have smallData := h.second.second.second.first.second.first
  have largeData := h.second.second.second.second.second.first
  have a := (Seq.mp.liftTree leftLaws).mp smallData
  have b := (Seq.mp.liftTree bigLeftLaws).mp largeData
  have l := (a.weak.mp p.first).second.second.second.second.spec.spec.spec.mp quantifiedArgs.first.weak
  have r : Seq Γ (imp binderPremise (iff (query 72 57 74) (overBig 74 84 72))) :=
    ((b.weak.mp p.second.first).second.second.second.second.spec.inst 60
      (by decide +kernel)).inst 57 (by decide +kernel)
  have smallReading : Seq Γ (iff (query 102 56 104) (overSmall 104 30 102)) :=
    fastConvert l (by decide +kernel)
  have aux : Seq Γ (padData 104 74 30 84) :=
    Seq.pair h.second.second.first.weak (Seq.pair quantifiedArgs.first.first.weak
      (Seq.pair h.first.first.second.weak p))
  have test := ((Seq.mp.liftTree conditionLeft).mp largeData).mp guardsHere
  have obs : Seq ctx (reading 47 48 30 84 102 72 55 58) :=
    fastConvert originalBody.second.first (by decide +kernel)
  have step := (((Seq.mp.liftTree sourceBranch).mp aux).mp test.weak).mp obs.weak
  have y := r.mp guardsHere.second.second.weak
  have z := chainRead smallReading (chainRead step (flipRead y))
  exact Seq.gen 104 (Seq.gen 74 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

private def allRight : Seq ctx (rightAt 56 57) := by
  let Γ := validPair 105 75 91 85::ctx
  have p : Seq Γ (validPair 105 75 91 85) := Seq.top
  have h := hypotheses
  have smallData := h.second.second.second.first.second.second
  have largeData := h.second.second.second.second.second.second
  have a := (Seq.mp.liftTree rightLaws).mp smallData
  have b := (Seq.mp.liftTree bigRightLaws).mp largeData
  have l := (a.weak.mp p.first).second.second.second.second.spec.spec.spec.mp quantifiedArgs.first.weak
  have r : Seq Γ (imp binderPremise (iff (query 73 57 75) (overBig 75 85 73))) :=
    ((b.weak.mp p.second.first).second.second.second.second.spec.inst 60
      (by decide +kernel)).inst 57 (by decide +kernel)
  have smallReading : Seq Γ (iff (query 103 56 105) (overSmall 105 91 103)) :=
    fastConvert l (by decide +kernel)
  have aux : Seq Γ (padData 105 75 91 85) :=
    Seq.pair h.second.second.first.weak (Seq.pair quantifiedArgs.first.first.weak
      (Seq.pair h.first.second.weak p))
  have test := ((Seq.mp.liftTree conditionRight).mp largeData).mp guardsHere
  have obs : Seq ctx (reading 47 48 91 85 103 73 55 58) :=
    fastConvert originalBody.second.second (by decide +kernel)
  have step := (((Seq.mp.liftTree targetBranch).mp aux).mp test.weak).mp obs.weak
  have y := r.mp guardsHere.second.second.weak
  have z := chainRead smallReading (chainRead step (flipRead y))
  exact Seq.gen 105 (Seq.gen 75 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

def quantifier : Universal := by
  have t : Seq ctx (imp binderPremise (mem 57 71)) :=
    ((grammarHere hypotheses).second.second.second.spec.inst 60 (by decide +kernel)).inst 57 (by decide +kernel)
  have v : Seq ctx (represents 56 57) := Seq.pair (t.mp guardsHere.second.second)
    (Seq.pair allLeft allRight)
  let Γ := [allArgs,comparisonData]
  have n : Seq Γ allArgs := Seq.top
  have a : Seq Γ (ex 58 (represents 55 58)) := fastConvert n.second (by decide +kernel)
  have b : Seq Γ (ex 59 guardCode) :=
    fastConvert ((Seq.mp.liftTree (binaryExists 1)).spec.inst 100 (by decide +kernel)) (by decide +kernel)
  have c : Seq Γ (ex 60 arrowCode) :=
    fastConvert (((Seq.mp.liftTree (binaryExists 3)).inst 59 (by decide +kernel)).inst 58
      (by decide +kernel)) (by decide +kernel)
  have d : Seq Γ (ex 57 binderCode) :=
    fastConvert ((Seq.mp.liftTree (binaryExists 4)).spec.inst 60 (by decide +kernel)) (by decide +kernel)
  have z : Seq Γ (good 56) := by
    apply Seq.obtainEx a _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx c.weak.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx d.weak.weak.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact existsAt 57 v (by decide +kernel)
  exact z.intro.intro.proof

end RelSyntax

/-- Every formula has a representative in the larger language. No external
induction over standard syntax is used. -/
def relativize : Relativization := RelSyntax.fromQuantifier RelSyntax.quantifier

def fromTruth (atStage : StageImage) (truth : Satisfaction) : Rule restricted elementarity :=
  fromRelativization atStage truth relativize

end LTF.UG1.Rel
