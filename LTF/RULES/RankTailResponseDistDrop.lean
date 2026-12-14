import LTF.RULES.RankTailResponseDrop

/-! A higher protected distribution row is tested at a concrete
actual update. If its antecedent is true but the updated consequent
is false, the true parent row forces a strictly lower raw failure.
A false universal head alone is never used to select that update. -/
namespace LTF.RULES.RankTail.ResponseDrop
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound code challenge q i body sourceEnv value updated : M}

/-- Source signs of a genuinely recoded candidate are consumed on
the exact slices of the actual response Mask. -/
theorem codedParent
    (candidate : Coded.Candidate h p s plan top bound code)
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) q) (inside : le q top)
    (typed : Assignment.Admissible (names h) sourceEnv)
    (domain : names h value)
    (allowed : lt value challenge ∨ Choice.chart selector i body sourceEnv value)
    (next : Next sourceEnv i value updated)
    (queries : ∀ d, lt d q → ∀ window, Lookup plan d window →
      lt (pair body updated) window)
    (badBody : ¬ Truncate.Read (Coded.Terminal code) body updated) :
    ∃ failure : Failure (Coded.Terminal code) h updated q (S body),
      ∀ window, Lookup plan failure.degree window →
        lt (pair failure.code updated) window := by
  obtain ⟨u,left⟩ := RankSlice.clip p q
  obtain ⟨v,right⟩ := RankSlice.clip s q
  have admitted := Assignment.preserves typed domain next.1
  have signs := candidate.sliceSigns source left right inside admitted queries
  obtain ⟨failure⟩ := positiveFailure source marked rank allowed domain next
    admitted left right (Coded.terminalDefined code) (Coded.atomicAt code updated)
    signs badBody
  refine ⟨failure,?_⟩
  intro window read
  exact MultiArchiveMax.pointSmall (lt_succ.mp failure.small)
    (queries failure.degree failure.lower window read)

/-- The value and both least updates are real inputs. The output
is a concrete failed checker row at a strictly smaller major degree. -/
theorem distributionAtValue
    {j a b aliasEnv aliasUpdate sourceKey : M}
    (candidate : Coded.Candidate h p s plan top bound code)
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) q) (inside : le q top)
    (typed : Assignment.Admissible (names h) sourceEnv)
    (wa : WF a) (wb : WF b) (fresh : Absent j a)
    (first : Key.Graph (num 0) sourceEnv (atom 4 i body) sourceKey)
    (second : Key.Graph (num 0) aliasEnv (atom 4 j (atom 3 a b)) sourceKey)
    (domain : names h value)
    (allowed : lt value challenge ∨ Choice.chart selector i body sourceEnv value)
    (next : Next sourceEnv i value updated)
    (aliasNext : Next aliasEnv j value aliasUpdate)
    (queries : ∀ d, lt d q → ∀ window, Lookup plan d window →
      lt (pair body updated) window)
    (condition : Truncate.Read (Coded.Terminal code) a aliasEnv)
    (badBody : ¬ Truncate.Read (Coded.Terminal code) b aliasUpdate) :
    ∃ failure : Failure (Coded.Terminal code) h updated q (S body),
      ∀ window, Lookup plan failure.degree window →
        lt (pair failure.code updated) window := by
  have binders := Patch.sameBinder first second
  subst j
  have formed : WF body := NormImages.wfAll (source.formed (.inl marked))
  obtain ⟨bodyKey,sourceGraph,aliasGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads formed first second next aliasNext
  have conditionAt : Truncate.Read (Coded.Terminal code) a aliasUpdate :=
    (Truncate.fresh wa fresh aliasNext.1).mp condition
  have falseSource : ¬ Truncate.Read (Coded.Terminal code) body updated := by
    intro yes
    have implication : Truncate.Read (Coded.Terminal code) (atom 3 a b) aliasUpdate :=
      (Truncate.readAt aliasGraph).mpr ((Truncate.readAt sourceGraph).mp yes)
    exact badBody ((Truncate.implication (Coded.terminalDefined code) a b aliasUpdate).mp
      implication conditionAt)
  exact codedParent candidate source marked rank inside typed domain allowed next
    queries falseSource

#print axioms codedParent
#print axioms distributionAtValue
end LTF.RULES.RankTail.ResponseDrop
