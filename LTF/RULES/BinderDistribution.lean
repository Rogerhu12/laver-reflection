import LTF.RULES.BinderFilter
import LTF.RULES.DistGeneral

/-! All distribution instances for one arbitrary internal variable share
one table. The claim concerns original Free compatibility and the
self-law for this variable; it does not assert the other binders'
self-laws or a simultaneous construction for all variables. -/
namespace LTF.RULES.BinderDistribution
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open DistFresh (Except Fresh)
open BinderEval
open BinderFilter (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e f a b c k t p s : M}

theorem fresh (wf : WF c) (absent : Absent i c) (same : Except i e f) :
    Eval h i t e c ↔ Eval h i t f c := by
  obtain ⟨z,read⟩ := Diagonal.existsLookup f i
  have step : Assignment.Change e i z f :=
    ⟨read,fun j ne y hit => (same j ne y).mp hit⟩
  let R := fun c => Fresh i c → (Eval h i t e c ↔ Eval h i t f c)
  have dp : Definable R := by
    unfold Definable R
    apply dp_imp
    · apply app₁ (DistFresh.defined i)
      apply dt_var
    · apply dp_iff
      · apply app₄ (evalDefined h)
        · apply dt_const
        · apply dt_const
        · apply dt_const
        · apply dt_var
      · apply app₄ (evalDefined h)
        · apply dt_const
        · apply dt_const
        · apply dt_const
        · apply dt_var
  suffices R c from this ⟨wf,absent⟩
  apply strong_induction_on c dp
  intro c ih formed
  rcases DistFresh.shape formed with leaf | ⟨d,rfl⟩ | ⟨d,q,rfl⟩
  · by_cases own : Own i c
    · exact (evalOwn own).trans (evalOwn own).symm
    · exact (evalOther leaf own).trans
        ((seedFresh formed.1 formed.2 step).trans (evalOther leaf own).symm)
  · exact (evalNeg d).trans
      ((not_congr (ih d (Choice.negSmall d) (DistFresh.underNeg formed))).trans
        (evalNeg d).symm)
  · have children := DistFresh.underImp formed
    exact (evalImp d q).trans
      ((imp_congr
        (ih d (Choice.leftSmall 3 d q) children.1)
        (ih q (Choice.rightSmall 3 d q) children.2)).trans
        (evalImp d q).symm)

theorem self (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (atom 4 i a) k) (yes : bit t (atom 4 i a)) : bit t a := by
  have body := (table.2.2.1 a small).mp yes e (exceptRefl i e) admitted
  exact (table.read (lt_trans (Choice.rightSmall 4 i a) small)).mpr body

theorem distribution (table : Table h i e k t)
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
  have argument := (fresh wf absent same).mp ((table.read aSmall).mp aTrue)
  exact (evalImp a b).mp implication argument

def SelfLaw (i k t : M) :=
  ∀ a, lt (atom 4 i a) k → (bit t (atom 4 i a) → bit t a)

def DistLaw (i k t : M) :=
  ∀ a b, WF a → Absent i a → lt (DistGeneral.code i a b) k →
    bit t (DistGeneral.code i a b)

/-- One actual internal table preserves the entire original support and
satisfies every fresh distribution instance with this same binder. -/
theorem joint (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (i cut : M) :
    ∃ t, Table h i e cut t ∧ Free.Compatible p s cut e t ∧
      SelfLaw i cut t ∧ DistLaw i cut t := by
  obtain ⟨t,table⟩ := BinderFilter.complete h i e cut
  exact ⟨t,table,table.compatible old admitted,
    fun _ small yes => self table admitted small yes,
    fun _ _ wf absent small => distribution table wf absent small⟩

theorem preserve (admitted : Assignment.Admissible (names h) e)
    (positive : Free.Positive (names h) (chart selector) c e) (i cut : M)
    (small : lt c cut) :
    ∃ p s t, Stable.Live (names h) (chart selector) p s ∧
      Free.Forces p s c e True ∧ Free.Compatible p s cut e t ∧
      bit t c ∧ SelfLaw i cut t ∧ DistLaw i cut t := by
  obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp positive
  obtain ⟨t,_,compatible,selfLaw,distLaw⟩ := joint live admitted i cut
  exact ⟨p,s,t,live,forced,compatible,(forced t (compatible.atCode small)).mpr trivial,
    selfLaw,distLaw⟩

#print axioms fresh
#print axioms distribution
#print axioms joint
#print axioms preserve
end LTF.RULES.BinderDistribution
