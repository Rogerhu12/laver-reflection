import LTF.RULES.RankTailFirstBinder
import LTF.RULES.RankTailAtomicKey
import LTF.RULES.RankTailArchive
import LTF.RULES.RankTailBudget

/-! The first universal layer is separated across actual assignments.
The negative witness and both updates come from the real selector.
All four resulting slices contain only atoms; one proved atomic
joint completion therefore compares both body queries. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h challenge p s r i a b c d e f key cut : M}

theorem firstBinderKeyConflict
    (source : Mask h challenge p s) (first : FirstBinder p s r)
    (large : le (witnessLimit f b) challenge)
    (leftAdmitted : Assignment.Admissible (names h) e)
    (rightAdmitted : Assignment.Admissible (names h) f)
    (positive : mark p (atom 4 i a) e) (negative : mark s (atom 4 i b) f)
    (leftGraph : Key.Graph (num 0) e (atom 4 i a) key)
    (rightGraph : Key.Graph (num 0) f (atom 4 i b) key)
    (degree : Degree (atom 4 i a) r) : False := by
  obtain ⟨bound,bounded⟩ := queryBound i a b e f
  obtain ⟨queries⟩ := reduce bounded large source source
    leftAdmitted rightAdmitted positive negative leftGraph rightGraph degree
  have atoms := firstBinderAtoms source first
    queries.positiveSlice queries.negativeSlice
  obtain ⟨t,table⟩ := atomicJoint
    (source.clip queries.positiveSlice queries.negativeSlice) atoms bound
  have leftKeep : Free.Includes queries.leftYes queries.leftNo
      queries.leftYes queries.leftNo :=
    ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩
  have rightKeep : Free.Includes queries.rightYes queries.rightNo
      queries.leftYes queries.leftNo := by
    constructor
    · intro code env hit
      exact (queries.positiveSlice code env).mpr
        ((queries.otherPositiveSlice code env).mp hit)
    · intro code env hit
      exact (queries.negativeSlice code env).mpr
        ((queries.otherNegativeSlice code env).mp hit)
  exact queries.jointConflict table leftKeep rightKeep

/-- One uniform challenge suffices for every pair in the source prefix.
The atomic cases need no budget. The universal case reflects its
binder from the common key before applying the lower-table reduction. -/
theorem firstDegreeKeyConflict
    (source : Mask h challenge p s) (first : FirstBinder p s r)
    (large : le (prefixWitnessLimit cut) challenge)
    (leftAdmitted : Assignment.Admissible (names h) e)
    (rightAdmitted : Assignment.Admissible (names h) f)
    (rightSmall : lt (pair d f) cut)
    (positive : mark p c e) (negative : mark s d f)
    (leftGraph : Key.Graph (num 0) e c key)
    (rightGraph : Key.Graph (num 0) f d key)
    (degree : Degree c r) : False := by
  obtain ⟨i,a,equal | equal | equal⟩ := source.leaf (.inl positive)
  · exact atomicKeyConflict source source ⟨i,a,.inl equal⟩
      leftGraph rightGraph positive negative
  · exact atomicKeyConflict source source ⟨i,a,.inr equal⟩
      leftGraph rightGraph positive negative
  · subst c
    obtain ⟨scope,bodyKey,rfl,adds,leftBody⟩ := leftGraph.all
    obtain ⟨other,otherScope,rightShape,otherAdds,rightBody⟩ := rightGraph.outputAll
    subst d
    have parts := sourcePointParts rightSmall
    have budget := le_trans
      (witnessLimitBelow (.inl parts.2.2) (.inl parts.2.1)) large
    exact firstBinderKeyConflict source first budget
      leftAdmitted rightAdmitted positive negative leftGraph rightGraph degree

/-- The layer is selected by internal leastness from an actual mark.
Separation then covers all admissible source assignments in the
chosen prefix and all source spellings of the common key. -/
theorem firstLayerKeySeparate
    (source : Mask h challenge p s)
    (large : le (prefixWitnessLimit cut) challenge)
    (hit : mark p (atom 4 i a) e ∨ mark s (atom 4 i a) e)
    (degree : Degree (atom 4 i a) r) :
    ∃ q, UniversalDegree p s q ∧
      ∀ c d e f key, Degree c q →
        Assignment.Admissible (names h) e →
        Assignment.Admissible (names h) f →
        lt (pair d f) cut →
        Key.Graph (num 0) e c key → Key.Graph (num 0) f d key →
        ¬ (mark p c e ∧ mark s d f) := by
  obtain ⟨q,present,first⟩ := firstBinderExists hit degree
  refine ⟨q,present,?_⟩
  intro c d e f key measured leftAdmitted rightAdmitted small leftGraph rightGraph signs
  exact firstDegreeKeyConflict source first large leftAdmitted rightAdmitted small
    signs.1 signs.2 leftGraph rightGraph measured

#print axioms firstBinderKeyConflict
#print axioms firstDegreeKeyConflict
#print axioms firstLayerKeySeparate
end LTF.RULES.RankTail
