import LTF.RULES.SeedDistribution
import LTF.RULES.RankBoolean

/-! Comparing two actual rebuilt filters. Only lower-degree non-own
leaf seeds need to agree. The induction follows the internal raw code
and compares all assignment updates in each own universal body. -/
namespace LTF.RULES.SeedCompare
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open BinderEval (Own)
variable {M : Type} [Ops M] [IsPA M]
variable {seed₀ seed₁ : M → M → Prop}
variable {h i e f c a k t u r : M}

theorem agree (defined₀ : Definable₂ seed₀) (defined₁ : Definable₂ seed₁)
    (old : SeedFilter.Table seed₀ h i e k t) (newTable : SeedFilter.Table seed₁ h i e k u)
    (matching : ∀ c f, RankSlice.Family r c → Free.Leaf c → ¬ Own i c →
      (seed₁ c f ↔ seed₀ c f))
    (member : RankBoolean.Hull r c) (small : lt c k) :
    GenericBinder.Eval seed₁ i u f c ↔ GenericBinder.Eval seed₀ i t f c := by
  let R := fun c => ∀ f, RankBoolean.Hull r c → lt c k →
    (GenericBinder.Eval seed₁ i u f c ↔ GenericBinder.Eval seed₀ i t f c)
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · apply app₁ (RankBoolean.defined r)
      apply dt_var
    apply dp_imp
    · apply dp_lt
      · apply dt_var
      · apply dt_const
    apply dp_iff
    · apply app₄ (GenericBinder.evalDefined defined₁)
      · apply dt_const
      · apply dt_const
      · apply dt_var
      · apply dt_var
    · apply app₄ (GenericBinder.evalDefined defined₀)
      · apply dt_const
      · apply dt_const
      · apply dt_var
      · apply dt_var
  suffices R c from this f member small
  apply strong_induction_on c dp
  intro c ih f member small
  have atLeaf (leaf : Free.Leaf c) :
      GenericBinder.Eval seed₁ i u f c ↔ GenericBinder.Eval seed₀ i t f c := by
    by_cases own : Own i c
    · obtain ⟨a,rfl⟩ := own
      have lower : lt a (atom 4 i a) := Choice.rightSmall 4 i a
      have bodyMember := RankBoolean.base (RankBoolean.leafFamily member leaf).body
      have bodies :
          SeedFilter.AllBody seed₁ h i e u a ↔ SeedFilter.AllBody seed₀ h i e t a := by
        constructor
        · intro every g same admitted
          exact (ih a lower g bodyMember (lt_trans lower small)).mp (every g same admitted)
        · intro every g same admitted
          exact (ih a lower g bodyMember (lt_trans lower small)).mpr (every g same admitted)
      have bits := (newTable.2.2.1 a small).trans
        (bodies.trans (old.2.2.1 a small).symm)
      exact (GenericBinder.evalOwn defined₁ ⟨a,rfl⟩).trans
        (bits.trans (GenericBinder.evalOwn defined₀ ⟨a,rfl⟩).symm)
    · exact (GenericBinder.evalOther defined₁ leaf own).trans
        ((matching c f (RankBoolean.leafFamily member leaf) leaf own).trans
          (GenericBinder.evalOther defined₀ leaf own).symm)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · exact (GenericBinder.evalNeg defined₁ a).trans
      ((not_congr (ih a (Choice.negSmall a) f
        (RankBoolean.negative member) (lt_trans (Choice.negSmall a) small))).trans
        (GenericBinder.evalNeg defined₀ a).symm)
  · have children := RankBoolean.implication member
    exact (GenericBinder.evalImp defined₁ a b).trans
      ((imp_congr
        (ih a (Choice.leftSmall 3 a b) f children.1
          (lt_trans (Choice.leftSmall 3 a b) small))
        (ih b (Choice.rightSmall 3 a b) f children.2
          (lt_trans (Choice.rightSmall 3 a b) small))).trans
        (GenericBinder.evalImp defined₀ a b).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem bits (defined₀ : Definable₂ seed₀) (defined₁ : Definable₂ seed₁)
    (old : SeedFilter.Table seed₀ h i e k t) (newTable : SeedFilter.Table seed₁ h i e k u)
    (matching : ∀ c f, RankSlice.Family r c → Free.Leaf c → ¬ Own i c →
      (seed₁ c f ↔ seed₀ c f))
    (member : RankBoolean.Hull r c) (small : lt c k) : bit u c ↔ bit t c :=
  (newTable.read small).trans
    ((agree defined₀ defined₁ old newTable matching member small).trans (old.read small).symm)

/-- An own-binder leaf is compared as soon as its body lies in the
common Boolean hull, even when the root itself is at the boundary. -/
theorem ownFromBody (defined₀ : Definable₂ seed₀) (defined₁ : Definable₂ seed₁)
    (old : SeedFilter.Table seed₀ h i e k t) (newTable : SeedFilter.Table seed₁ h i e k u)
    (matching : ∀ c f, RankSlice.Family r c → Free.Leaf c → ¬ Own i c →
      (seed₁ c f ↔ seed₀ c f))
    (member : RankBoolean.Hull r a) (small : lt (atom 4 i a) k) :
    bit u (atom 4 i a) ↔ bit t (atom 4 i a) := by
  have childSmall := lt_trans (Choice.rightSmall 4 i a) small
  have bodies :
      SeedFilter.AllBody seed₁ h i e u a ↔ SeedFilter.AllBody seed₀ h i e t a := by
    constructor
    · intro every g same admitted
      exact (agree defined₀ defined₁ old newTable matching member childSmall).mp
        (every g same admitted)
    · intro every g same admitted
      exact (agree defined₀ defined₁ old newTable matching member childSmall).mpr
        (every g same admitted)
  exact (newTable.2.2.1 a small).trans (bodies.trans (old.2.2.1 a small).symm)

/-- A new non-own key at degree r leaves every own-binder leaf at
that same degree unchanged: its actual body has degree strictly < r. -/
theorem ownAtBoundary (defined₀ : Definable₂ seed₀) (defined₁ : Definable₂ seed₁)
    (old : SeedFilter.Table seed₀ h i e k t) (newTable : SeedFilter.Table seed₁ h i e k u)
    (matching : ∀ c f, RankSlice.Family r c → Free.Leaf c → ¬ Own i c →
      (seed₁ c f ↔ seed₀ c f))
    (wf : LTF.LA2.Checker.WF a)
    (degree : KeyDegree.Degree (atom 4 i a) r) (small : lt (atom 4 i a) k) :
    bit u (atom 4 i a) ↔ bit t (atom 4 i a) := by
  obtain ⟨s,child⟩ := KeyDegree.total a
  have lower : RankSlice.Family r a :=
    ⟨wf,s,child,KeyDegree.forallBody wf degree child⟩
  exact ownFromBody defined₀ defined₁ old newTable matching (RankBoolean.base lower) small

#print axioms agree
#print axioms bits
#print axioms ownAtBoundary
end LTF.RULES.SeedCompare
