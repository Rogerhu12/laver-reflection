import LTF.RULES.SeedAlignment
import LTF.RULES.BinderRules
import LTF.H6.FreeAtoms

/-! Rebuilding a key-invariant seed preserves actual safe instances
at the selected binder and all raw equality-substitution instances.
Atomic correctness follows from the seed's original-sign guarantee. -/
namespace LTF.RULES.SeedRules
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst)
open BinderEval (exceptRefl exceptOfChange)
open GenericBinder
open SeedFilter (Table)
open SeedAlignment (KeyInvariant)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e a d x y z w k t p s : M}
variable {seed : M → M → Prop}

theorem equality (defined : Definable₂ seed) (correct : Correct h seed)
    (table : Table seed h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (low : lt (atom 0 x y) k) (hx : Lookup e x z) (hy : Lookup e y w) :
    bit t (atom 0 x y) ↔ z = w := by
  have signs := GenericBinder.sound defined correct table.2.2.2 low
    (exceptRefl i e) admitted
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact signs.2 ((Free.equality hx hy).2.mpr no) ((table.read low).mp yes)
  · intro equal
    exact (table.read low).mpr (signs.1 ((Free.equality hx hy).1.mpr equal))

theorem instantiation (defined : Definable₂ seed) (stable : KeyInvariant seed)
    (table : Table seed h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (wf : WF a) (safe : Safe i y a) (run : Subst i y a d)
    (small : lt (KeyTruth.instCode i a d) k) :
    bit t (KeyTruth.instCode i a d) := by
  have headSmall : lt (atom 4 i a) k :=
    lt_trans (Choice.leftSmall 3 (atom 4 i a) d) small
  have bodySmall : lt a k := lt_trans (Choice.rightSmall 4 i a) headSmall
  have targetSmall : lt d k := lt_trans (Choice.rightSmall 3 (atom 4 i a) d) small
  apply ((table.1 _ small (atom 4 i a)).2 d rfl).mpr
  intro headTrue
  obtain ⟨z,read⟩ := Diagonal.existsLookup e y
  obtain ⟨f,step⟩ := Assignment.replaceName i z e
  have valid := Assignment.preserves admitted (admitted y z read) step
  have body := (table.2.2.1 a headSmall).mp headTrue f (exceptOfChange step) valid
  obtain ⟨r,left⟩ := Key.total f a (num 0)
  obtain ⟨s,right⟩ := Key.total e d (num 0)
  have equal := Key.substituted wf safe run ⟨z,read,step⟩ left right
  rw [← equal] at right
  have matched := SeedAlignment.sameKey defined stable table wf (RawTree.substWF wf run)
    bodySmall targetSmall (exceptOfChange step) (exceptRefl i e) left right
  exact (table.read targetSmall).mpr (matched.mp body)

theorem substitution (defined : Definable₂ seed) (correct : Correct h seed)
    (stable : KeyInvariant seed) (table : Table seed h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (wf : WF a) (safe : Safe x y a) (run : Subst x y a d)
    (small : lt (Norm.substitution x y a d) k) :
    bit t (Norm.substitution x y a d) := by
  have innerSmall : lt (atom 3 a d) k :=
    lt_trans (Choice.rightSmall 3 (atom 0 x y) (atom 3 a d)) small
  have sourceSmall : lt a k := lt_trans (Choice.leftSmall 3 a d) innerSmall
  have targetSmall : lt d k := lt_trans (Choice.rightSmall 3 a d) innerSmall
  have eqSmall : lt (atom 0 x y) k :=
    lt_trans (Choice.leftSmall 3 (atom 0 x y) (atom 3 a d)) small
  apply ((table.1 _ small (atom 0 x y)).2 (atom 3 a d) rfl).mpr
  intro eqTrue
  apply ((table.1 _ innerSmall a).2 d rfl).mpr
  intro sourceTrue
  obtain ⟨z,hz⟩ := Diagonal.existsLookup e x
  obtain ⟨w,hw⟩ := Diagonal.existsLookup e y
  have sameValue := (equality defined correct table admitted eqSmall hz hw).mp eqTrue
  have otherRead : Lookup e y z := sameValue.symm ▸ hw
  have relation : SubstitutionEnv.Replaces x y e e :=
    ⟨z,otherRead,⟨hz,fun _ _ _ hit => hit⟩⟩
  obtain ⟨r,left⟩ := Key.total e a (num 0)
  obtain ⟨s,right⟩ := Key.total e d (num 0)
  have equal := Key.substituted wf safe run relation left right
  rw [← equal] at right
  exact (SeedAlignment.aligned defined stable table wf (RawTree.substWF wf run)
    sourceSmall targetSmall left right).mp sourceTrue

/-- All these rules share one actual table and the whole original
persistent support; the seed-invariance premises are not completions. -/
theorem joint (defined : Definable₂ seed) (correct : Correct h seed)
    (stable : KeyInvariant seed)
    (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (i cut : M) :
    ∃ t, Table seed h i e cut t ∧ Free.Compatible p s cut e t ∧
      BinderDistribution.SelfLaw i cut t ∧ BinderDistribution.DistLaw i cut t ∧
      BinderRules.InstLaw i cut t ∧ EqualityCompletion.Law cut t := by
  obtain ⟨t,table⟩ := SeedFilter.complete defined correct i e cut
  exact ⟨t,table,table.compatible defined correct old admitted,
    fun _ small yes => SeedDistribution.self table admitted small yes,
    fun _ _ wf absent small => SeedDistribution.distribution defined
      (SeedAlignment.freshSeed stable i) table wf absent small,
    fun _ _ _ wf safe run small =>
      instantiation defined stable table admitted wf safe run small,
    fun _ _ _ _ small wf safe run =>
      substitution defined correct stable table admitted wf safe run small⟩

#print axioms equality
#print axioms instantiation
#print axioms substitution
#print axioms joint
end LTF.RULES.SeedRules
