import LTF.RULES.RankTailCofinalBatch
import LTF.RULES.RankTailPinnedFamily
import LTF.RULES.RankTailBatchPatch

/-! The simultaneous cofinal maximum has actual eligible keys and
is inhabited by the original pinned chosen key. -/
namespace LTF.RULES.RankTail.OwnBatches
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h nodes base q key : M}

def Eligible (h nodes base q key : M) :=
  ∃ i body env, lt (pair (atom 4 i body) env) nodes ∧ WF body ∧
    Assignment.Admissible (names h) env ∧ Degree (atom 4 i body) q ∧
    ¬ mark base (atom 4 i body) env ∧
    Key.Graph (num 0) env (atom 4 i body) key

theorem eligibleDefined (h nodes base q : M) :
    Definable (Eligible h nodes base q) := by
  unfold Definable Eligible atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ KeyDegree.defined
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_ex

theorem Eligible.atRank (eligible : Eligible h nodes base q key) :
    Coded.UniversalAt q key := by
  obtain ⟨i,body,env,_,wf,_,rank,_,origin⟩ := eligible
  exact ⟨Truncate.universalKey origin,atom 4 i body,env,
    RawTree.wfAllIntro i wf,origin,rank⟩

theorem Eligible.bounded {bound : M} (eligible : Eligible h nodes base q key)
    (keys : ∀ c e key, lt (pair c e) nodes →
      Key.Graph (num 0) e c key → lt key bound) : lt key bound := by
  obtain ⟨i,body,env,small,_,_,_,_,origin⟩ := eligible
  exact keys _ _ _ small origin

theorem Saturated.atRank {F : M → M → Prop} {bound chosen : M}
    (state : Saturated h F (Eligible h nodes base q) bound chosen) :
    BatchPatch.AtRank q state.code :=
  fun key added => Eligible.atRank (state.member.2.2.1 key added)

end LTF.RULES.RankTail.OwnBatches

namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph a d bound i body env : M}

local notation "FamilyHere" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

/-- Construct the cofinal maximum from the actual original chosen
key and the pinned own clauses. All graph coefficients stay fixed. -/
theorem chooseCofinalBatch
    (every : ∀ requested, ∃ table, FamilyHere requested table)
    (small : lt (pair (atom 4 i body) env) k)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q)
    (denied : ¬ mark base (atom 4 i body) env)
    (origin : Key.Graph (num 0) env (atom 4 i body) chosen)
    (keys : ∀ c e key, lt (pair c e) k →
      Key.Graph (num 0) e c key → lt key bound) :
    Nonempty (OwnBatches.Saturated h FamilyHere
      (OwnBatches.Eligible h k base q) bound chosen) := by
  have eligible : OwnBatches.Eligible h k base q chosen :=
    ⟨i,body,env,small,wf,typed,rank,denied,origin⟩
  have initial := OwnBatches.singleton (eligible.bounded keys) eligible
    (F := FamilyHere) (by
      intro cut
      obtain ⟨table,good⟩ := every cut
      exact ⟨table,good,good.own⟩)
  exact OwnBatches.choose
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d)
    (OwnBatches.eligibleDefined h k base q) initial

#print axioms chooseCofinalBatch
end LTF.RULES.RankTail.FiniteRefutation.Pinned
