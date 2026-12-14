import LTF.RULES.BinderMixed
import LTF.RULES.BinderRules

/-! A single fixed-binder distribution table also validates every
binder's instantiation rule and every self-instance, including
malformed self-bodies. Equality substitutions use this same table.
Only the distribution family remains restricted to the fixed binder. -/
namespace LTF.RULES.BinderAllInst
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst)
open BinderEval
open BinderFilter (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {h i j e f a d y z key k t p s : M}

theorem notOwnAll (different : j ≠ i) : ¬ Own i (atom 4 j a) := by
  rintro ⟨b,equal⟩
  exact different (pair_inj (pair_inj equal).2).1

theorem atValue (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (wf : WF a) (targetWF : WF d)
    (headSmall : lt (atom 4 j a) k) (targetSmall : lt d k)
    (yes : bit t (atom 4 j a)) (domain : names h z)
    (step : Assignment.Change e j z f)
    (bodyGraph : Key.Graph (num 0) f a key)
    (targetGraph : Key.Graph (num 0) e d key) : bit t d := by
  by_cases atBinder : j = i
  · subst j
    have valid := Assignment.preserves admitted domain step
    have body := (table.2.2.1 a headSmall).mp yes f (exceptOfChange step) valid
    have equal := BinderAlignment.sameKey table wf targetWF
      (lt_trans (Choice.rightSmall 4 i a) headSmall) targetSmall
      (exceptOfChange step) (exceptRefl i e) bodyGraph targetGraph
    exact (table.read targetSmall).mpr (equal.mp body)
  · obtain ⟨headKey,headGraph⟩ := Key.total e (atom 4 j a) (num 0)
    have headWF := RawTree.wfAllIntro j wf
    have leaf : Free.Leaf (atom 4 j a) := ⟨j,a,.inr (.inr rfl)⟩
    have read : Eval h i t e (atom 4 j a) ↔ OldKeyReading.Truth h headKey :=
      (evalOther leaf (notOwnAll atBinder)).trans
        (BinderAlignment.seedKey headWF headGraph)
    have trueKey := read.mp ((table.read headSmall).mp yes)
    obtain ⟨source,g,sourceWF,admittedG,other,positive⟩ :=
      (OldKeyReading.truthLeaf (Key.leaf headGraph leaf)).mp trueKey
    obtain ⟨scope,bodyKey,rfl,adds,body⟩ := headGraph.all
    obtain ⟨b,scope',rfl,adds',otherBody⟩ := other.outputAll
    have moved := otherBody.changeScope (fun q => (adds' q).trans (adds q).symm)
    obtain ⟨g',sourceStep⟩ := Assignment.replaceName j z g
    have sourcePositive := Free.instantiate positive domain sourceStep
    have valid := Assignment.preserves admittedG domain sourceStep
    obtain ⟨otherKey,sourceGraph⟩ := Key.total g' b (num 0)
    have equal := Key.release wf adds step sourceStep body moved bodyGraph sourceGraph
    rw [← equal] at sourceGraph
    exact (table.read targetSmall).mpr
      ((BinderMixed.sound table targetWF (NormImages.wfAll sourceWF) targetSmall
        (exceptRefl i e) admitted valid targetGraph sourceGraph).1 sourcePositive)

theorem self (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (atom 4 j a) k) (yes : bit t (atom 4 j a)) : bit t a := by
  have childSmall : lt a k := lt_trans (Choice.rightSmall 4 j a) small
  obtain ⟨z,read⟩ := Diagonal.existsLookup e j
  have unchanged : Assignment.Change e j z e := ⟨read,fun _ _ _ hit => hit⟩
  by_cases wf : WF a
  · obtain ⟨key,graph⟩ := Key.total e a (num 0)
    exact atValue table admitted wf wf small childSmall yes
      (admitted j z read) unchanged graph graph
  by_cases atBinder : j = i
  · subst j
    exact BinderDistribution.self table admitted small yes
  have seeded := (evalOther ⟨j,a,.inr (.inr rfl)⟩ (notOwnAll atBinder)).mp
    ((table.read small).mp yes)
  rcases seeded with ⟨formed,_⟩ | ⟨_,positive⟩
  · exact (wf (NormImages.wfAll formed)).elim
  · have body := Free.instantiate positive (admitted j z read) unchanged
    exact (table.read childSmall).mpr
      ((BinderEval.sound table.2.2.2 childSmall (exceptRefl i e) admitted).1 body)

theorem instantiation (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (wf : WF a) (safe : Safe j y a) (run : Subst j y a d)
    (small : lt (KeyTruth.instCode j a d) k) :
    bit t (KeyTruth.instCode j a d) := by
  have headSmall : lt (atom 4 j a) k :=
    lt_trans (Choice.leftSmall 3 (atom 4 j a) d) small
  have targetSmall : lt d k := lt_trans (Choice.rightSmall 3 (atom 4 j a) d) small
  apply ((table.1 _ small (atom 4 j a)).2 d rfl).mpr
  intro yes
  obtain ⟨z,read⟩ := Diagonal.existsLookup e y
  obtain ⟨f,step⟩ := Assignment.replaceName j z e
  obtain ⟨bodyKey,bodyGraph⟩ := Key.total f a (num 0)
  obtain ⟨targetKey,targetGraph⟩ := Key.total e d (num 0)
  have equal := Key.substituted wf safe run ⟨z,read,step⟩ bodyGraph targetGraph
  rw [← equal] at targetGraph
  exact atValue table admitted wf (RawTree.substWF wf run) headSmall targetSmall
    yes (admitted y z read) step bodyGraph targetGraph

/-- The original whole support and all three listed families use one
actual internal table; no independent tables are unioned. -/
theorem joint (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (i cut : M) :
    ∃ t, Table h i e cut t ∧ Free.Compatible p s cut e t ∧
      (∀ j, BinderDistribution.SelfLaw j cut t) ∧
      KeyTruth.InstLaw cut t ∧ BinderDistribution.DistLaw i cut t ∧
      EqualityCompletion.Law cut t := by
  obtain ⟨t,table⟩ := BinderFilter.complete h i e cut
  exact ⟨t,table,table.compatible old admitted,
    fun _ _ small yes => self table admitted small yes,
    fun _ _ _ _ small wf safe run => instantiation table admitted wf safe run small,
    fun _ _ wf absent small => BinderDistribution.distribution table wf absent small,
    fun _ _ _ _ small wf safe run => BinderRules.substitution table admitted wf safe run small⟩

#print axioms atValue
#print axioms self
#print axioms instantiation
#print axioms joint
end LTF.RULES.BinderAllInst
