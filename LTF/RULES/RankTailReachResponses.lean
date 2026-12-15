import LTF.RULES.RankTailReachMask
import LTF.RULES.RankTailAtomicResponses

/-! The actual dependency pruning preserves the entire family of
response tables. Only the finite representation is changed; the
seed and every literal table-prefix bit remain fixed. -/
namespace LTF.RULES.RankTail.Dependency
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS cut table k old : M}

def ResponseFamily (h r seedP seedS cut table : M) :=
  ∃ p s a d u v, Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
    Pruned h cut p s seedP seedS a d ∧
    RankSlice.Slice a r u ∧ RankSlice.Slice d r v ∧
    GlobalFiniteTable h u v cut table

def AtomicFamily (h r seedP seedS cut table : M) :=
  ResponseFamily h r seedP seedS cut table ∧
    AtomicResponses.AtomicTable h cut table

theorem ResponseFamily.forget
    (response : ResponseFamily h r seedP seedS cut table) :
    ResponsePrefixes.Family h r seedP seedS cut table := by
  obtain ⟨p,s,a,d,u,v,source,keep,pruned,left,right,joint⟩ := response
  exact ⟨a,d,u,v,pruned.mask source,pruned.keeps keep,left,right,joint⟩

theorem response (old : ResponsePrefixes.Family h r seedP seedS cut table) :
    ResponseFamily h r seedP seedS cut table := by
  obtain ⟨p,s,oldU,oldV,source,keep,oldLeft,oldRight,joint⟩ := old
  obtain ⟨a,d,_,_,pruned⟩ := prune h cut p s seedP seedS
  obtain ⟨u,left⟩ := RankSlice.clip a r
  obtain ⟨v,right⟩ := RankSlice.clip d r
  have lowerKeep : Free.Includes u v oldU oldV := by
    constructor
    · intro c e hit
      exact oldLeft.keeps (left.member hit)
        (pruned.forget.1 c e (left.forget hit))
    · intro c e hit
      exact oldRight.keeps (right.member hit)
        (pruned.forget.2 c e (right.forget hit))
  exact ⟨p,s,a,d,u,v,source,keep,pruned,left,right,joint.pull lowerKeep⟩

theorem responseIff :
    ResponseFamily h r seedP seedS cut table ↔
      ResponsePrefixes.Family h r seedP seedS cut table :=
  ⟨ResponseFamily.forget,response⟩

theorem atomicIff :
    AtomicFamily h r seedP seedS cut table ↔
      AtomicResponses.Family h r seedP seedS cut table := by
  constructor
  · rintro ⟨actual,atoms⟩
    exact ⟨actual.forget,atoms⟩
  · rintro ⟨actual,atoms⟩
    exact ⟨response actual,atoms⟩

theorem responseEq (h r seedP seedS : M) :
    ResponseFamily h r seedP seedS = ResponsePrefixes.Family h r seedP seedS := by
  funext cut table
  exact propext responseIff

theorem atomicEq (h r seedP seedS : M) :
    AtomicFamily h r seedP seedS = AtomicResponses.Family h r seedP seedS := by
  funext cut table
  exact propext atomicIff

theorem responseDefined (h r seedP seedS : M) :
    Definable₂ (ResponseFamily h r seedP seedS) := by
  rw [responseEq]
  exact ResponsePrefixes.familyDefined h r seedP seedS

theorem atomicDefined (h r seedP seedS : M) :
    Definable₂ (AtomicFamily h r seedP seedS) := by
  rw [atomicEq]
  exact AtomicResponses.familyDefined h r seedP seedS

theorem responseClosed (h r seedP seedS : M) :
    ExtendibleTables.Closed (ResponseFamily h r seedP seedS) := by
  rw [responseEq]
  exact ResponsePrefixes.familyClosed h r seedP seedS

theorem atomicClosed (h r seedP seedS : M) :
    ExtendibleTables.Closed (AtomicFamily h r seedP seedS) := by
  rw [atomicEq]
  exact AtomicResponses.familyClosed h r seedP seedS

/-- No further choice or thinning of a persistent history is needed. -/
theorem atomicStableIff :
    ExtendibleTables.Extendible (AtomicFamily h r seedP seedS) k old ↔
      ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) k old := by
  rw [atomicEq]

theorem liveExtension (source : Live h seedP seedS) (b : M) :
    ∃ p s u v, Mask h b p s ∧ Free.Includes seedP seedS p s ∧
      Pruned h b p s seedP seedS u v ∧ Mask h b u v ∧
      Free.Includes seedP seedS u v := by
  obtain ⟨p,s,original,keep⟩ := source b
  obtain ⟨u,v,_,_,pruned⟩ := prune h b p s seedP seedS
  exact ⟨p,s,u,v,original,keep,pruned,pruned.mask original,pruned.keeps keep⟩

#print axioms response
#print axioms atomicStableIff
#print axioms liveExtension
end LTF.RULES.RankTail.Dependency
