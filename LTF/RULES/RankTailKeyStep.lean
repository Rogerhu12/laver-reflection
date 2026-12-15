import LTF.RULES.RankTailEventual
import LTF.RULES.RankTailAtomicKey

/-! The lower-rank joint induction hypothesis discharges actual
opposite source marks, including across different assignments.
The query and challenge bounds are chosen before the mask extension.
This is the sign-collision part of the induction step; it does not
replace the remaining conditional distribution completion argument. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s u v i a b c d e f key : M}

theorem RankedLive.universalConflict
    (source : RankedLive h r p s)
    (lowerJoint : ∀ q, lt q r → Joint h q)
    (leftAdmitted : Assignment.Admissible (names h) e)
    (rightAdmitted : Assignment.Admissible (names h) f)
    (positive : mark p (atom 4 i a) e) (negative : mark s (atom 4 i b) f)
    (leftGraph : Key.Graph (num 0) e (atom 4 i a) key)
    (rightGraph : Key.Graph (num 0) f (atom 4 i b) key) : False := by
  obtain ⟨_,q,degree,lower⟩ := source.closed _ e (.inl positive)
  obtain ⟨bound,bounded⟩ := queryBound i a b e f
  obtain ⟨threshold,complete⟩ := (lowerJoint q lower).eventually bound
  let challenge := add threshold (witnessLimit f b)
  have large : le (witnessLimit f b) challenge := le_add_left _ _
  have enough : le threshold challenge := le_add_right _ _
  obtain ⟨u,v,mask,keep,_⟩ := source challenge
  obtain ⟨queries⟩ := reduce bounded large mask mask
    leftAdmitted rightAdmitted (keep.1 _ e positive) (keep.2 _ f negative)
    leftGraph rightGraph degree
  have lowerMask := mask.clip queries.positiveSlice queries.negativeSlice
  have lowerClosed := RankPersistent.closed queries.positiveSlice queries.negativeSlice
  obtain ⟨t,table⟩ := complete queries.leftYes queries.leftNo
    (weakenBound lowerMask enough) lowerClosed
  have own : Free.Includes queries.leftYes queries.leftNo
      queries.leftYes queries.leftNo :=
    ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩
  have other : Free.Includes queries.rightYes queries.rightNo
      queries.leftYes queries.leftNo := by
    constructor
    · intro code env hit
      exact (queries.positiveSlice code env).mpr
        ((queries.otherPositiveSlice code env).mp hit)
    · intro code env hit
      exact (queries.negativeSlice code env).mpr
        ((queries.otherNegativeSlice code env).mp hit)
  exact queries.jointConflict table own other

theorem RankedLive.atomicConflict
    (source : RankedLive h r p s)
    (shape : ∃ i j, c = atom 0 i j ∨ c = atom 1 i j)
    (leftGraph : Key.Graph (num 0) e c key)
    (rightGraph : Key.Graph (num 0) f d key)
    (positive : mark p c e) (negative : mark s d f) : False := by
  obtain ⟨u,v,mask,keep,_⟩ := source (num 0)
  exact atomicKeyConflict mask mask shape leftGraph rightGraph
    (keep.1 c e positive) (keep.2 d f negative)

/-- The leaf constructor is reflected from the common actual-value
key, so the quantified branch has the same binder on both sides. -/
theorem RankedLive.keyConflict
    (source : RankedLive h r p s)
    (lowerJoint : ∀ q, lt q r → Joint h q)
    (leftAdmitted : Assignment.Admissible (names h) e)
    (rightAdmitted : Assignment.Admissible (names h) f)
    (leftGraph : Key.Graph (num 0) e c key)
    (rightGraph : Key.Graph (num 0) f d key)
    (positive : mark p c e) (negative : mark s d f) : False := by
  obtain ⟨i,a,equal | equal | equal⟩ := source.live.leaf (.inl positive)
  · exact source.atomicConflict ⟨i,a,.inl equal⟩
      leftGraph rightGraph positive negative
  · exact source.atomicConflict ⟨i,a,.inr equal⟩
      leftGraph rightGraph positive negative
  · subst c
    obtain ⟨scope,bodyKey,rfl,adds,leftBody⟩ := leftGraph.all
    obtain ⟨other,otherScope,rightShape,otherAdds,rightBody⟩ := rightGraph.outputAll
    subst d
    exact source.universalConflict lowerJoint leftAdmitted rightAdmitted
      positive negative leftGraph rightGraph

theorem rankedCrossKey
    (left : RankedLive h r p s) (right : RankedLive h r u v)
    (lowerJoint : ∀ q, lt q r → Joint h q)
    (leftAdmitted : Assignment.Admissible (names h) e)
    (rightAdmitted : Assignment.Admissible (names h) f)
    (leftGraph : Key.Graph (num 0) e c key)
    (rightGraph : Key.Graph (num 0) f d key)
    (positive : mark p c e) (negative : mark v d f) : False := by
  obtain ⟨a,b,source,first,second⟩ := left.merge right
  exact source.keyConflict lowerJoint leftAdmitted rightAdmitted
    leftGraph rightGraph (first.1 c e positive) (second.2 d f negative)

#print axioms RankedLive.universalConflict
#print axioms RankedLive.keyConflict
#print axioms rankedCrossKey
end LTF.RULES.RankTail
