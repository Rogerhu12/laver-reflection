import LTF.RULES.BinderAlignment
import LTF.RULES.EqualityCompletion

/-! The same one-binder filter table supports every safe instantiation
at that binder and all raw equality substitutions. The latter may
involve any names, and all three families share the original support. -/
namespace LTF.RULES.BinderRules
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst)
open BinderEval
open BinderFilter (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e a d x y z w k t p s : M}

theorem equality (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (low : lt (atom 0 x y) k) (hx : Lookup e x z) (hy : Lookup e y w) :
    bit t (atom 0 x y) ↔ z = w := by
  have wf := RawTree.wfEqIntro x y
  have seed : Seed h (atom 0 x y) e ↔ OldKeyReading.Read h (atom 0 x y) e := by
    simp [Seed,wf]
  exact (table.read low).trans
    ((evalOther ⟨x,y,.inl rfl⟩ (BinderAlignment.notOwnEq i x y)).trans
      (seed.trans (OldKeyReading.equality admitted hx hy)))

theorem instantiation (table : Table h i e k t)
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
  have matched := BinderAlignment.sameKey table wf (RawTree.substWF wf run)
    bodySmall targetSmall (exceptOfChange step) (exceptRefl i e) left right
  exact (table.read targetSmall).mpr (matched.mp body)

theorem substitution (table : Table h i e k t)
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
  have sameValue := (equality table admitted eqSmall hz hw).mp eqTrue
  have otherRead : Lookup e y z := sameValue.symm ▸ hw
  have relation : SubstitutionEnv.Replaces x y e e :=
    ⟨z,otherRead,⟨hz,fun _ _ _ hit => hit⟩⟩
  obtain ⟨r,left⟩ := Key.total e a (num 0)
  obtain ⟨s,right⟩ := Key.total e d (num 0)
  have equal := Key.substituted wf safe run relation left right
  rw [← equal] at right
  exact (BinderAlignment.aligned table wf (RawTree.substWF wf run)
    sourceSmall targetSmall left right).mp sourceTrue

def InstLaw (i k t : M) :=
  ∀ y a d, WF a → Safe i y a → Subst i y a d →
    lt (KeyTruth.instCode i a d) k → bit t (KeyTruth.instCode i a d)

theorem joint (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (i cut : M) :
    ∃ t, Table h i e cut t ∧ Free.Compatible p s cut e t ∧
      BinderDistribution.SelfLaw i cut t ∧ BinderDistribution.DistLaw i cut t ∧
      InstLaw i cut t ∧ EqualityCompletion.Law cut t := by
  obtain ⟨t,table⟩ := BinderFilter.complete h i e cut
  exact ⟨t,table,table.compatible old admitted,
    fun _ small yes => BinderDistribution.self table admitted small yes,
    fun _ _ wf absent small => BinderDistribution.distribution table wf absent small,
    fun _ _ _ wf safe run small => instantiation table admitted wf safe run small,
    fun _ _ _ _ small wf safe run => substitution table admitted wf safe run small⟩

#print axioms instantiation
#print axioms substitution
#print axioms joint
end LTF.RULES.BinderRules
