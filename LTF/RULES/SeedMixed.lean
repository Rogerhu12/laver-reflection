import LTF.RULES.SeedPatch

/-! Any correct key-invariant seed retains original signs from
arbitrary source codes and admitted assignments. Only the actual
target representative decreases in the internal induction. -/
namespace LTF.RULES.SeedMixed
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open DistFresh (Except)
open BinderEval (Own)
open GenericBinder
open SeedFilter (Table AllBody)
open SeedAlignment (KeyInvariant)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e f g c d key k t : M}
variable {seed : M → M → Prop}

def Claim (seed : M → M → Prop) (h i e k t c : M) :=
  ∀ d f g key, WF c → WF d → lt c k → Except i e g →
    Assignment.Admissible (names h) g → Assignment.Admissible (names h) f →
    Key.Graph (num 0) g c key → Key.Graph (num 0) f d key →
      (Free.Positive (names h) (chart selector) d f → Eval seed i t g c) ∧
      (Free.Negative (names h) (chart selector) d f → ¬ Eval seed i t g c)

theorem claimDefined (defined : Definable₂ seed) (h i e k t : M) : Definable (Claim seed h i e k t) := by
  unfold Definable Claim
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply app₁ NormImages.wfDefined
    apply dt_var
  apply dp_imp
  · apply app₁ NormImages.wfDefined
    apply dt_var
  apply dp_imp
  · apply dp_lt
    · apply dt_var
    · apply dt_const
  apply dp_imp
  · unfold DistFresh.Except
    apply dp_all
    apply dp_imp
    · apply dp_not
      apply dp_eq
      · apply dt_var
      · apply dt_const
    apply dp_all
    apply dp_iff
    · apply Assignment.dpLookup
      · apply dt_const
      · apply dt_var
      · apply dt_var
    · apply Assignment.dpLookup
      · apply dt_var
      · apply dt_var
      · apply dt_var
  apply dp_imp
  · apply SelfInner.admittedDef
    · apply dt_const
    · apply dt_var
  apply dp_imp
  · apply SelfInner.admittedDef
    · apply dt_const
    · apply dt_var
  apply dp_imp
  · apply app₄ Key.defGraph
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var
  apply dp_imp
  · apply app₄ Key.defGraph
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var
  apply dp_and
  · apply dp_imp
    · apply DistCode.positiveDef selector
      · apply dt_const
      · apply dt_var
      · apply dt_var
    apply app₄ (evalDefined defined)
    · apply dt_const
    · apply dt_const
    · apply dt_var
    · apply dt_var
  · apply dp_imp
    · apply DistCode.negativeDef selector
      · apply dt_const
      · apply dt_var
      · apply dt_var
    apply dp_not
    apply app₄ (evalDefined defined)
    · apply dt_const
    · apply dt_const
    · apply dt_var
    · apply dt_var

theorem sound (defined : Definable₂ seed) (correct : Correct h seed)
    (stable : KeyInvariant seed) (table : Table seed h i e k t)
    (wc : WF c) (wd : WF d) (small : lt c k) (same : Except i e g)
    (targetAdmitted : Assignment.Admissible (names h) g)
    (sourceAdmitted : Assignment.Admissible (names h) f)
    (left : Key.Graph (num 0) g c key) (right : Key.Graph (num 0) f d key) :
    (Free.Positive (names h) (chart selector) d f → Eval seed i t g c) ∧
    (Free.Negative (names h) (chart selector) d f → ¬ Eval seed i t g c) := by
  suffices Claim seed h i e k t c from
    this d f g key wc wd small same targetAdmitted sourceAdmitted left right
  apply strong_induction_on c (claimDefined defined h i e k t)
  intro c ih d f g key wc wd small same targetAdmitted sourceAdmitted left right
  by_cases leaf : Free.Leaf c
  · by_cases own : Own i c
    · obtain ⟨a,rfl⟩ := own
      obtain ⟨scope,bodyKey,rfl,adds,body⟩ := left.all
      obtain ⟨b,scope',rfl,adds',other⟩ := right.outputAll
      have moved := other.changeScope (fun j => (adds' j).trans (adds j).symm)
      have wa := NormImages.wfAll wc
      have wb := NormImages.wfAll wd
      have lower : lt a (atom 4 i a) := Choice.rightSmall 4 i a
      have childSmall : lt a k := lt_trans lower small
      constructor
      · intro positive
        apply (evalOwn defined ⟨a,rfl⟩).mpr
        apply (table.2.2.1 a small).mpr
        intro w sameW admittedW
        obtain ⟨z,read⟩ := Diagonal.existsLookup w i
        have targetStep : Assignment.Change g i z w :=
          ⟨read,fun j ne y hit => (sameW j ne y).mp ((same j ne y).mpr hit)⟩
        obtain ⟨f',sourceStep⟩ := Assignment.replaceName i z f
        have admittedF := Assignment.preserves sourceAdmitted (admittedW i z read) sourceStep
        have bodyPositive := Free.instantiate positive (admittedW i z read) sourceStep
        obtain ⟨r,targetGraph⟩ := Key.total w a (num 0)
        obtain ⟨q,sourceGraph⟩ := Key.total f' b (num 0)
        have equal := Key.release wa adds targetStep sourceStep body moved targetGraph sourceGraph
        rw [← equal] at sourceGraph
        exact (ih a lower b f' w r wa wb childSmall sameW
          admittedW admittedF targetGraph sourceGraph).1 bodyPositive
      · intro negative yes
        have every := (table.2.2.1 a small).mp ((evalOwn defined ⟨a,rfl⟩).mp yes)
        obtain ⟨z,domain,_,f',next,bodyNegative⟩ := Free.selectorCounter negative
        obtain ⟨w,targetStep⟩ := Assignment.replaceName i z g
        have sameW : Except i e w :=
          fun j ne y => (same j ne y).trans (SubstitutionEnv.away targetStep ne).symm
        have admittedW := Assignment.preserves targetAdmitted domain targetStep
        have admittedF := Assignment.preserves sourceAdmitted domain next.1
        obtain ⟨r,targetGraph⟩ := Key.total w a (num 0)
        obtain ⟨q,sourceGraph⟩ := Key.total f' b (num 0)
        have equal := Key.release wa adds targetStep next.1 body moved targetGraph sourceGraph
        rw [← equal] at sourceGraph
        exact (ih a lower b f' w r wa wb childSmall sameW
          admittedW admittedF targetGraph sourceGraph).2 bodyNegative
          (every w sameW admittedW)
    · have sourceLeaf : Free.Leaf d :=
        Key.leafReflect right (Key.leaf left leaf)
      have read : Eval seed i t g c ↔ seed d f :=
        (evalOther defined leaf own).trans (SeedAlignment.seedSame stable wc wd left right)
      constructor
      · intro positive
        exact read.mpr ((correct d f sourceLeaf sourceAdmitted).1 positive)
      · intro negative yes
        exact (correct d f sourceLeaf sourceAdmitted).2 negative (read.mp yes)
  · apply SeedPatch.sourceSigns defined stable table
      (cap := S c) (fun a low => lt_of_le_of_lt (lt_succ.mp low) small)
      same wc (lt_succ_self c) wd sourceAdmitted left right
    intro a b q low wa wb sourceLeaf targetGraph sourceGraph
    rcases lt_succ.mp low with lower | equal
    · exact ih a lower b f g q wa wb (lt_trans lower small) same
        targetAdmitted sourceAdmitted targetGraph sourceGraph
    · subst a
      exact (leaf (Key.leafReflect targetGraph (Key.leaf sourceGraph sourceLeaf))).elim

#print axioms claimDefined
#print axioms sound
end LTF.RULES.SeedMixed
