import LTF.RULES.BinderRaise
import LTF.RULES.SeedDistribution

/-! Rebuilding the fixed-binder filter after a change of seed preserves
every low-degree Boolean request. The induction follows actual raw
code; an own-binder body's smaller degree supplies its recursive
comparison at all admissible updates. -/
namespace LTF.RULES.SeedRank
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open BinderEval (Own)
variable {M : Type} [Ops M] [IsPA M]
variable {seed : M → M → Prop}
variable {h i e f g c d key chosen k t u r : M}

theorem ownTransport (left : Key.Graph (num 0) f c key)
    (right : Key.Graph (num 0) g d key) (own : Own i d) : Own i c := by
  obtain ⟨a,rfl⟩ := own
  obtain ⟨scope,bodyKey,rfl,_,_⟩ := right.all
  obtain ⟨b,_,equal,_,_⟩ := left.outputAll
  exact ⟨b,equal⟩

/-- The global extension changes only keys whose binder is the one
being filtered. Every other actual leaf still reads the old origin. -/
theorem globalOther (leaf : Free.Leaf c) (other : ¬ Own i c)
    (graph : Key.Graph (num 0) f c key) :
    BinderGlobal.Truth h i e k t key ↔ OldKeyReading.Truth h key := by
  have keyLeaf := Key.leaf graph leaf
  have fromRepresentative {d g : M} (wf : WF d)
      (run : Key.Graph (num 0) g d key) :
      BinderEval.Eval h i t g d ↔ OldKeyReading.Truth h key := by
    have formed : Free.Leaf d := Key.leafReflect run keyLeaf
    have outside : ¬ Own i d := fun own => other (ownTransport graph run own)
    exact (BinderEval.evalOther formed outside).trans (BinderAlignment.seedKey wf run)
  constructor
  · intro yes
    rcases (BinderGlobal.truthLeaf keyLeaf).mp yes with
      ⟨d,g,_,wf,_,_,run,value⟩ | ⟨_,origin⟩
    · exact (fromRepresentative wf run).mp value
    · exact (OldKeyReading.truthLeaf keyLeaf).mpr origin
  · intro yes
    apply (BinderGlobal.truthLeaf keyLeaf).mpr
    by_cases represented : BinderGlobal.Represented h i e k key
    · obtain ⟨d,g,low,wf,same,admitted,run⟩ := represented
      exact .inl ⟨d,g,low,wf,same,admitted,run,
        (fromRepresentative wf run).mpr yes⟩
    · exact .inr ⟨represented,(OldKeyReading.truthLeaf keyLeaf).mp yes⟩

theorem raisedOther {rootCode rootEnv : M}
    (formed : WF rootCode) (degree : KeyDegree.Degree rootCode r)
    (origin : Key.Graph (num 0) rootEnv rootCode chosen)
    (member : RankSlice.Family r c) (leaf : Free.Leaf c) (other : ¬ Own i c) :
    BinderRaise.Seed h i e k t chosen c f ↔ BinderEval.Seed h c f := by
  have left : BinderRaise.Seed h i e k t chosen c f ↔
      BinderRaise.Read h i e k t chosen c f := by
    simp [BinderRaise.Seed,member.1]
  have right : BinderEval.Seed h c f ↔ OldKeyReading.Read h c f := by
    simp [BinderEval.Seed,member.1]
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  have global : BinderGlobal.Read h i e k t c f ↔ OldKeyReading.Read h c f :=
    (BinderGlobal.readAt graph).trans
      ((globalOther leaf other graph).trans (OldKeyReading.readAt graph).symm)
  exact left.trans
    ((BinderRaise.readBelow formed degree origin (RankBoolean.base member)).trans
      (global.trans right.symm))

theorem agree (defined : Definable₂ seed)
    (old : BinderFilter.Table h i e k t) (newTable : SeedFilter.Table seed h i e k u)
    (matching : ∀ c f, RankSlice.Family r c → Free.Leaf c → ¬ Own i c →
      (seed c f ↔ BinderEval.Seed h c f))
    (member : RankBoolean.Hull r c) (small : lt c k) :
    GenericBinder.Eval seed i u f c ↔ BinderEval.Eval h i t f c := by
  let R := fun c => ∀ f, RankBoolean.Hull r c → lt c k →
    (GenericBinder.Eval seed i u f c ↔ BinderEval.Eval h i t f c)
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
    · apply app₄ (GenericBinder.evalDefined defined)
      · apply dt_const
      · apply dt_const
      · apply dt_var
      · apply dt_var
    · apply app₄ (BinderEval.evalDefined h)
      · apply dt_const
      · apply dt_const
      · apply dt_var
      · apply dt_var
  suffices R c from this f member small
  apply strong_induction_on c dp
  intro c ih f member small
  have atLeaf (leaf : Free.Leaf c) :
      GenericBinder.Eval seed i u f c ↔ BinderEval.Eval h i t f c := by
    by_cases own : Own i c
    · obtain ⟨a,rfl⟩ := own
      have lower : lt a (atom 4 i a) := Choice.rightSmall 4 i a
      have bodyMember := RankBoolean.base (RankBoolean.leafFamily member leaf).body
      have bodies :
          SeedFilter.AllBody seed h i e u a ↔ BinderFilter.AllBody h i e t a := by
        constructor
        · intro every g same admitted
          exact (ih a lower g bodyMember (lt_trans lower small)).mp (every g same admitted)
        · intro every g same admitted
          exact (ih a lower g bodyMember (lt_trans lower small)).mpr (every g same admitted)
      have bits := (newTable.2.2.1 a small).trans
        (bodies.trans (old.2.2.1 a small).symm)
      exact (GenericBinder.evalOwn defined ⟨a,rfl⟩).trans
        (bits.trans (BinderEval.evalOwn ⟨a,rfl⟩).symm)
    · exact (GenericBinder.evalOther defined leaf own).trans
        ((matching c f (RankBoolean.leafFamily member leaf) leaf own).trans
          (BinderEval.evalOther leaf own).symm)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · exact (GenericBinder.evalNeg defined a).trans
      ((not_congr (ih a (Choice.negSmall a) f
        (RankBoolean.negative member) (lt_trans (Choice.negSmall a) small))).trans
        (BinderEval.evalNeg a).symm)
  · have children := RankBoolean.implication member
    exact (GenericBinder.evalImp defined a b).trans
      ((imp_congr
        (ih a (Choice.leftSmall 3 a b) f children.1
          (lt_trans (Choice.leftSmall 3 a b) small))
        (ih b (Choice.rightSmall 3 a b) f children.2
          (lt_trans (Choice.rightSmall 3 a b) small))).trans
        (BinderEval.evalImp a b).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem bits (defined : Definable₂ seed)
    (old : BinderFilter.Table h i e k t) (newTable : SeedFilter.Table seed h i e k u)
    (matching : ∀ c f, RankSlice.Family r c → Free.Leaf c → ¬ Own i c →
      (seed c f ↔ BinderEval.Seed h c f))
    (member : RankBoolean.Hull r c) (small : lt c k) : bit u c ↔ bit t c :=
  (newTable.read small).trans
    ((agree defined old newTable matching member small).trans (old.read small).symm)

#print axioms globalOther
#print axioms raisedOther
#print axioms agree
#print axioms bits
end LTF.RULES.SeedRank
