import LTF.RULES.RankTailQueryWindows
import LTF.RULES.RankTailBatchEventual
import LTF.RULES.RankTailAtomicResponses

/-! Query plans which also retain the original response family.
The geometric expansion is augmented by a genuine finite-prefix
stabilization threshold, chosen before any later table or Mask.
No projection is substituted for the family and no raw-rule exit
is inferred from an abstract failure of extension. -/
namespace LTF.RULES.RankTail.Windows
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {seed n start plan q t upper lower larger : M}

def Stabilizes (F : M → M → Prop) (upper lower : M) :=
  ∀ cut table, le lower cut → F cut table →
    ExtendibleTables.Extendible F upper table

def ResponseCover (F : M → M → Prop) (seed upper lower : M) :=
  Cover seed upper lower ∧ Stabilizes F upper lower

theorem stabilizesDefined (defined : Definable₂ F) :
    Definable₂ (Stabilizes F) := by
  unfold Definable₂ Stabilizes le
  repeat' first
    | apply app₂ (ExtendibleTables.defined defined)
    | apply app₂ defined
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_or
    | apply dp_imp
    | apply dp_all

theorem responseCoverDefined (defined : Definable₂ F) (seed : M) :
    Definable₂ (ResponseCover F seed) := by
  unfold Definable₂ ResponseCover
  apply dp_and
  · apply app₂ (coverDefined seed) <;> apply dt_var
  · apply app₂ (stabilizesDefined defined) <;> apply dt_var

theorem Stabilizes.grow (stable : Stabilizes F upper lower)
    (more : le lower larger) : Stabilizes F upper larger :=
  fun cut table above member =>
    stable cut table (le_trans more above) member

theorem ResponseCover.grow (covered : ResponseCover F seed upper lower)
    (more : le lower larger) : ResponseCover F seed upper larger :=
  ⟨covered.1.grow more,covered.2.grow more⟩

/-- This threshold is constructed for the fixed actual family.
Its existence does not assume that any proposed reading extends. -/
theorem responseCoverExists (defined : Definable₂ F)
    (closed : ExtendibleTables.Closed F) (seed upper : M) :
    ∃ lower, le upper lower ∧ ResponseCover F seed upper lower := by
  obtain ⟨geometric,ordered,cover⟩ := coverExists seed upper
  obtain ⟨threshold,stable⟩ :=
    ExtendibleTables.eventuallyStable defined closed upper
  let lower := add geometric threshold
  have geometricRoom : le geometric lower := le_add_right geometric threshold
  have thresholdRoom : le threshold lower := le_add_left geometric threshold
  exact ⟨lower,le_trans ordered geometricRoom,cover.grow geometricRoom,
    fun cut table above member => stable cut table (le_trans thresholdRoom above) member⟩

/-- The entire internally long plan precedes the choice of each
responding Mask and table. The same family occurs at every step. -/
theorem responseBuild (defined : Definable₂ F)
    (closed : ExtendibleTables.Closed F) (seed n start : M) :
    ∃ plan, Plan (ResponseCover F seed) n start plan :=
  existsPlan (responseCoverDefined defined seed)
    (responseCoverExists defined closed seed) n start

theorem Plan.responseGeometry
    (built : Plan (ResponseCover F seed) n start plan) :
    Plan (Cover seed) n start plan := by
  refine ⟨built.1,?_⟩
  intro q u v small high low
  have step := built.2 q u v small high low
  exact ⟨step.1,step.2.1⟩

/-- Both the real geometric bounds and stabilization persist across
any strict rank drop, including a nonstandard number of steps. -/
theorem Plan.responseBelow
    (built : Plan (ResponseCover F seed) n start plan)
    (smaller : lt t q) (within : le q n)
    (atUpper : Lookup plan q upper) (atLower : Lookup plan t lower) :
    ResponseCover F seed upper lower := by
  rcases zero_or_succ q with equal | ⟨j,equal⟩
  · subst q
    exact (not_lt_zero t smaller).elim
  · subst q
    obtain ⟨middle,atMiddle⟩ := Diagonal.existsLookup plan j
    have jInside : le j n := le_trans (le_of_lt (lt_succ_self j)) within
    have step := built.2 j upper middle
      (lt_of_lt_of_le (lt_succ_self j) within) atUpper atMiddle
    exact ResponseCover.grow step.2
      (built.monotone (lt_succ.mp smaller) jInside atMiddle atLower)

theorem Plan.responseStable {cut table : M}
    (built : Plan (ResponseCover F seed) n start plan)
    (smaller : lt t q) (within : le q n)
    (atUpper : Lookup plan q upper) (atLower : Lookup plan t lower)
    (room : le lower cut) (actual : F cut table) :
    ExtendibleTables.Extendible F upper table :=
  (built.responseBelow smaller within atUpper atLower).2 cut table room actual

/-- One actual bottom table has an extendible prefix at every
positive rank window of this plan. The table itself is unchanged. -/
theorem Plan.nonzeroStable {bottom table : M}
    (built : Plan (ResponseCover F seed) n start plan)
    (first : Lookup plan (num 0) bottom) (actual : F bottom table)
    (positive : lt (num 0) q) (within : le q n)
    (atRank : Lookup plan q upper) :
    ExtendibleTables.Extendible F upper table :=
  built.responseStable positive within atRank first (le_refl bottom) actual

/-- Specialization retains the original seed and AtomicResponses
family. No later response code appears in the plan parameters. -/
theorem atomicResponsePlan (h r seedP seedS seed n start : M) :
    ∃ plan,
      Plan (Cover seed) n start plan ∧
      ∀ q t upper lower, lt t q → le q n →
        Lookup plan q upper → Lookup plan t lower →
        ∀ cut table, le lower cut →
          AtomicResponses.Family h r seedP seedS cut table →
          ExtendibleTables.Extendible
            (AtomicResponses.Family h r seedP seedS) upper table := by
  obtain ⟨plan,built⟩ := responseBuild
    (AtomicResponses.familyDefined h r seedP seedS)
    (AtomicResponses.familyClosed h r seedP seedS) seed n start
  exact ⟨plan,built.responseGeometry,fun q t upper lower smaller within
    atUpper atLower cut table room actual =>
      built.responseStable smaller within atUpper atLower room actual⟩

#print axioms responseCoverExists
#print axioms responseBuild
#print axioms Plan.responseBelow
#print axioms Plan.nonzeroStable
#print axioms atomicResponsePlan
end LTF.RULES.RankTail.Windows
