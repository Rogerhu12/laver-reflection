import LTF.RULES.SeedMixed

/-! An actual old positive origin supplies any instance in a rebuilt
seed table. The origin may use another source formula and assignment;
its source code is not required to lie below the target cutoff. -/
namespace LTF.RULES.SeedOrigin
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open GenericBinder (Correct)
open SeedFilter (Table)
open SeedAlignment (KeyInvariant)
variable {M : Type} [Ops M] [IsPA M]
variable {seed : M → M → Prop}
variable {h i j e f a d headKey key z k t : M}

theorem atValue (defined : Definable₂ seed) (correct : Correct h seed)
    (stable : KeyInvariant seed) (table : Table seed h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (wf : WF a) (targetWF : WF d) (small : lt d k)
    (head : Key.Graph (num 0) e (atom 4 j a) headKey)
    (origin : OldKeyReading.Origin h headKey)
    (domain : names h z) (step : Assignment.Change e j z f)
    (bodyGraph : Key.Graph (num 0) f a key)
    (targetGraph : Key.Graph (num 0) e d key) : bit t d := by
  obtain ⟨c,g,wc,valid,other,positive⟩ := origin
  obtain ⟨scope,bodyKey,rfl,adds,body⟩ := head.all
  obtain ⟨b,scope',rfl,adds',otherBody⟩ := other.outputAll
  have moved := otherBody.changeScope (fun q => (adds' q).trans (adds q).symm)
  obtain ⟨g',sourceStep⟩ := Assignment.replaceName j z g
  have sourcePositive := Free.instantiate positive domain sourceStep
  have sourceAdmitted := Assignment.preserves valid domain sourceStep
  obtain ⟨sourceKey,sourceGraph⟩ := Key.total g' b (num 0)
  have equal := Key.release wf adds step sourceStep body moved bodyGraph sourceGraph
  rw [← equal] at sourceGraph
  exact (table.read small).mpr
    ((SeedMixed.sound defined correct stable table targetWF (NormImages.wfAll wc)
      small (BinderEval.exceptRefl i e) admitted sourceAdmitted
      targetGraph sourceGraph).1 sourcePositive)

#print axioms atValue
end LTF.RULES.SeedOrigin
