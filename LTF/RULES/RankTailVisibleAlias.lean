import LTF.RULES.RankTailActualMinimum
import LTF.RULES.RankTailBoundedClauses

/-! A genuinely visible key has a small universal representative.
Response and false-prefix bits are transported to that representative
inside the same actual family; a numeric key bound alone is not used. -/
namespace LTF.RULES.RankTail.VisibleAlias
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS nodes historyCut current i body env degree key values : M}

theorem universal
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (visible : ∃ c e, WF c ∧ Assignment.Admissible (names h) e ∧
      lt (pair c e) nodes ∧ Key.Graph (num 0) e c key) :
    ∃ other otherEnv, WF other ∧ Assignment.Admissible (names h) otherEnv ∧
      lt (pair (atom 4 i other) otherEnv) nodes ∧
      Key.Graph (num 0) otherEnv (atom 4 i other) key := by
  obtain ⟨c,e,wf,typed,point,graph⟩ := visible
  obtain ⟨scope,bodyKey,header,_,_⟩ := origin.all
  have shaped : Key.Graph (num 0) e c (atom 4 (Key.boundKey i) bodyKey) :=
    header ▸ graph
  obtain ⟨other,otherScope,shape,_,_⟩ := shaped.outputAll
  subst c
  exact ⟨other,e,NormImages.wfAll wf,typed,point,graph⟩

theorem falseRepresentative
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (room : le nodes historyCut)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree)
    (sourcePoint : lt (pair (atom 4 i body) env) historyCut)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (denied : ¬ mark current (atom 4 i body) env)
    (visible : ∃ c e, WF c ∧ Assignment.Admissible (names h) e ∧
      lt (pair c e) nodes ∧ Key.Graph (num 0) e c key) :
    ∃ other otherEnv, WF other ∧ Assignment.Admissible (names h) otherEnv ∧
      lt (pair (atom 4 i other) otherEnv) nodes ∧
      Degree (atom 4 i other) degree ∧
      Key.Graph (num 0) otherEnv (atom 4 i other) key ∧
      ¬ mark current (atom 4 i other) otherEnv := by
  obtain ⟨other,otherEnv,formed,admitted,small,graph⟩ := universal origin visible
  obtain ⟨otherDegree,otherRank⟩ := KeyDegree.total (atom 4 i other)
  have same := Key.measureCoincide (RawTree.wfAllIntro i wf)
    origin graph rank otherRank
  have atDegree : Degree (atom 4 i other) degree := same.symm ▸ otherRank
  have coherent := RelativeResponses.prefixCoherent actual stable
    (RawTree.wfAllIntro i wf) (RawTree.wfAllIntro i formed)
    typed admitted sourcePoint (lt_of_lt_of_le small room) origin graph
  exact ⟨other,otherEnv,formed,admitted,small,atDegree,graph,
    fun yes => denied (coherent.mpr yes)⟩

theorem totalMinimum
    (defined : Definable₂ F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (room : le nodes historyCut)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree)
    (sourcePoint : lt (pair (atom 4 i body) env) historyCut)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (denied : ¬ mark current (atom 4 i body) env)
    (response : RelativeResponses.Responds F h historyCut current i body env)
    (visible : ∃ c e, WF c ∧ Assignment.Admissible (names h) e ∧
      lt (pair c e) nodes ∧ Key.Graph (num 0) e c key) :
    ∃ selected : RelativeResponses.Minimum F h nodes historyCut current,
      le selected.degree degree := by
  obtain ⟨other,otherEnv,formed,admitted,small,atDegree,graph,falseHead⟩ :=
    falseRepresentative actual stable room wf typed rank sourcePoint origin denied visible
  exact RelativeResponses.fromResponse defined stable small formed admitted atDegree falseHead
    (RelativeResponses.Responds.alias actual response wf formed typed admitted origin graph)

theorem boundedMinimum
    (defined : Definable₂ F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (room : le nodes historyCut)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree)
    (sourcePoint : lt (pair (atom 4 i body) env) historyCut)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (denied : ¬ mark current (atom 4 i body) env)
    (response : BoundedResponses.Responds F h values historyCut current i body env)
    (visible : ∃ c e, WF c ∧ Assignment.Admissible (names h) e ∧
      lt (pair c e) nodes ∧ Key.Graph (num 0) e c key) :
    ∃ selected : BoundedResponses.Minimum F h values nodes historyCut current,
      le selected.degree degree := by
  obtain ⟨other,otherEnv,formed,admitted,small,atDegree,graph,falseHead⟩ :=
    falseRepresentative actual stable room wf typed rank sourcePoint origin denied visible
  exact BoundedResponses.fromResponse defined stable small formed admitted atDegree falseHead
    (BoundedResponses.Responds.alias actual response wf formed typed admitted origin graph)

#print axioms universal
#print axioms falseRepresentative
#print axioms totalMinimum
#print axioms boundedMinimum
end LTF.RULES.RankTail.VisibleAlias
