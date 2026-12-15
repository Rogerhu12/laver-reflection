import LTF.RULES.SeedFilter
import LTF.RULES.BinderDistribution

/-! Restoring every distribution instance for one fixed binder after
a change of seed. The seed's absence invariance is explicit; existence
and compatibility of the common table follow from SeedFilter. -/
namespace LTF.RULES.SeedDistribution
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open DistFresh (Except)
open BinderEval (Own exceptRefl)
open GenericBinder (Correct Eval)
open SeedFilter (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {seed : M → M → Prop}
variable {h i e f a b c k t p s : M}

def FreshSeed (seed : M → M → Prop) (i : M) :=
  ∀ c e f, WF c → Absent i c → Except i e f → (seed c e ↔ seed c f)

theorem fresh (defined : Definable₂ seed) (stable : FreshSeed seed i)
    (wf : WF c) (absent : Absent i c) (same : Except i e f) :
    Eval seed i t e c ↔ Eval seed i t f c := by
  let R := fun c => DistFresh.Fresh i c →
    (Eval seed i t e c ↔ Eval seed i t f c)
  have dp : Definable R := by
    unfold Definable R
    apply dp_imp
    · apply app₁ (DistFresh.defined i)
      apply dt_var
    · apply dp_iff
      · apply app₄ (GenericBinder.evalDefined defined)
        · apply dt_const
        · apply dt_const
        · apply dt_const
        · apply dt_var
      · apply app₄ (GenericBinder.evalDefined defined)
        · apply dt_const
        · apply dt_const
        · apply dt_const
        · apply dt_var
  suffices R c from this ⟨wf,absent⟩
  apply strong_induction_on c dp
  intro c ih formed
  rcases DistFresh.shape formed with leaf | ⟨d,rfl⟩ | ⟨d,q,rfl⟩
  · by_cases own : Own i c
    · exact (GenericBinder.evalOwn defined own).trans
        (GenericBinder.evalOwn defined own).symm
    · exact (GenericBinder.evalOther defined leaf own).trans
        ((stable c e f formed.1 formed.2 same).trans
          (GenericBinder.evalOther defined leaf own).symm)
  · exact (GenericBinder.evalNeg defined d).trans
      ((not_congr (ih d (Choice.negSmall d) (DistFresh.underNeg formed))).trans
        (GenericBinder.evalNeg defined d).symm)
  · have children := DistFresh.underImp formed
    exact (GenericBinder.evalImp defined d q).trans
      ((imp_congr
        (ih d (Choice.leftSmall 3 d q) children.1)
        (ih q (Choice.rightSmall 3 d q) children.2)).trans
        (GenericBinder.evalImp defined d q).symm)

theorem self (table : Table seed h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (atom 4 i a) k) (yes : bit t (atom 4 i a)) : bit t a := by
  have body := (table.2.2.1 a small).mp yes e (exceptRefl i e) admitted
  exact (table.read (lt_trans (Choice.rightSmall 4 i a) small)).mpr body

theorem distribution (defined : Definable₂ seed) (stable : FreshSeed seed i)
    (table : Table seed h i e k t)
    (wf : WF a) (absent : Absent i a)
    (small : lt (DistGeneral.code i a b) k) :
    bit t (DistGeneral.code i a b) := by
  let left := atom 4 i (atom 3 a b)
  let right := atom 4 i b
  let inner := atom 3 a right
  have leftSmall : lt left k :=
    lt_trans (Choice.leftSmall 3 left inner) small
  have innerSmall : lt inner k :=
    lt_trans (Choice.rightSmall 3 left inner) small
  have aSmall : lt a k := lt_trans (Choice.leftSmall 3 a right) innerSmall
  have rightSmall : lt right k := lt_trans (Choice.rightSmall 3 a right) innerSmall
  apply ((table.1 _ small left).2 inner rfl).mpr
  intro leftTrue
  apply ((table.1 _ innerSmall a).2 right rfl).mpr
  intro aTrue
  apply (table.2.2.1 b rightSmall).mpr
  intro f same admitted
  have implication := (table.2.2.1 (atom 3 a b) leftSmall).mp leftTrue f same admitted
  have argument := (fresh defined stable wf absent same).mp ((table.read aSmall).mp aTrue)
  exact (GenericBinder.evalImp defined a b).mp implication argument

/-- One actual internally finite table retains the entire original
live support and all fixed-binder distribution and self instances. -/
theorem joint (defined : Definable₂ seed) (correct : Correct h seed)
    (stable : FreshSeed seed i)
    (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, Table seed h i e cut t ∧ Free.Compatible p s cut e t ∧
      BinderDistribution.SelfLaw i cut t ∧ BinderDistribution.DistLaw i cut t := by
  obtain ⟨t,table⟩ := SeedFilter.complete defined correct i e cut
  exact ⟨t,table,table.compatible defined correct old admitted,
    fun _ small yes => self table admitted small yes,
    fun _ _ wf absent small => distribution defined stable table wf absent small⟩

/-- The original seed discharges the generalized hypotheses. -/
theorem originalCorrect (h : M) : Correct h (BinderEval.Seed h) :=
  fun _ _ _ admitted =>
    ⟨BinderEval.seedPositive admitted,BinderEval.seedNegative admitted⟩

theorem originalFresh (h i : M) : FreshSeed (BinderEval.Seed h) i := by
  intro c e f wf absent same
  obtain ⟨z,read⟩ := Diagonal.existsLookup f i
  exact BinderEval.seedFresh wf absent
    ⟨read,fun j ne y hit => (same j ne y).mp hit⟩

#print axioms fresh
#print axioms distribution
#print axioms joint
#print axioms originalCorrect
end LTF.RULES.SeedDistribution
