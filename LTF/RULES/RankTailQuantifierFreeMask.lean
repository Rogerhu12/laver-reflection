import LTF.RULES.RankTailQuantifierFreeGuard
import LTF.RULES.RankTailFiniteMarked

/-! Uniform finite-mask consumption for quantifier-free distribution
guards. The query prefix and the lower-joint challenge are fixed
before the responding mask is chosen. The response is not assumed
to be Live. Both source signs are its actual literal markers. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h top plan n start seed bottom : M}

/-- A single preselected challenge works for every actual response
mask and every applicable row in the original finite catalogue.
Adding the complete finite atomic diagram is a real Mask merge. -/
theorem uniformGuards
    (lowerJoint : ∀ q, lt q top → Joint h q) (cut requested : M) :
    ∃ challenge, le requested challenge ∧
      ∀ p s, Mask h challenge p s →
      ∀ r, lt r top →
      ∀ i sourceBody sourceEnv majorKey j a d env k negativeBody negativeEnv targetKey,
        mark p (atom 4 i sourceBody) sourceEnv →
        Degree (atom 4 i sourceBody) r →
        Assignment.Admissible (names h) sourceEnv →
        lt (pair (atom 4 i sourceBody) sourceEnv) cut →
        Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) majorKey →
        Form a → WF d → Absent j a →
        Assignment.Admissible (names h) env →
        lt (pair (atom 4 j (atom 3 a d))
          (pair (atom 3 a (atom 4 j d)) env)) cut →
        Key.Graph (num 0) env (atom 4 j (atom 3 a d)) majorKey →
        mark s (atom 4 k negativeBody) negativeEnv →
        Assignment.Admissible (names h) negativeEnv →
        lt (pair (atom 4 k negativeBody) negativeEnv) cut →
        Key.Graph (num 0) env (atom 4 j d) targetKey →
        Key.Graph (num 0) negativeEnv (atom 4 k negativeBody) targetKey →
        ¬ AtomicPrefix.Value a env := by
  obtain ⟨bound,challenge,room,enough,box,large,ready⟩ :=
    FiniteMarked.prepare lowerJoint cut requested
  refine ⟨challenge,enough,?_⟩
  intro p s source r smaller i sourceBody sourceEnv majorKey
    j a d env k negativeBody negativeEnv targetKey
    positive rank typedSource smallSource root member wd fresh typed
    smallRow alias negative typedNegative smallNegative target negativeGraph
  obtain ⟨yes,no,augmented,keep,covers⟩ := AtomicPrefix.attachMask source bound
  obtain ⟨u,left⟩ := RankSlice.clip yes r
  obtain ⟨v,right⟩ := RankSlice.clip no r
  obtain ⟨table,actual⟩ := ready r smaller yes no u v augmented left right
  have atomCover := covers.slice left right (universalDegreeLower rank)
  have atoms : AtomicResponses.AtomicTable h bound table :=
    fun c e shape admitted point => atomCover.read actual admitted point shape
  have tailSmall : lt (pair (atom 3 a (atom 4 j d)) env) bound :=
    lt_of_lt_of_le
      (lt_trans (snd_lt_pair (atom 4 j (atom 3 a d))
        (pair (atom 3 a (atom 4 j d)) env)) smallRow) room
  have conditionSmall : lt (pair a env) bound :=
    MultiArchiveMax.pointSmall (.inl (Choice.leftSmall 3 a (atom 4 j d))) tailSmall
  have reads := actualRead actual atoms member typed conditionSmall
  have excluded := FiniteMarked.excludesCondition box room large augmented
    (keep.1 _ _ positive) rank typedSource smallSource root left right actual
    (formed member) wd fresh typed smallRow alias
    (keep.2 _ _ negative) typedNegative smallNegative target negativeGraph
  exact fun value => excluded (reads.mpr value)

/-- The finite record prefix is computed solely from the zeroth
window. It does not contain the code of the later response mask. -/
def guardRecords (bottom : M) := pair bottom (pair bottom bottom)

private theorem recordBelow {i a d env : M}
    (small : lt (pair (DistGeneral.code i a d) env) bottom) :
    lt (pair (atom 4 i (atom 3 a d))
      (pair (atom 3 a (atom 4 i d)) env)) (guardRecords bottom) := by
  have codeSmall : lt (DistGeneral.code i a d) bottom :=
    lt_trans (fst_lt_pair (DistGeneral.code i a d) env) small
  have envSmall : lt env bottom :=
    lt_trans (snd_lt_pair (DistGeneral.code i a d) env) small
  have headSmall : lt (atom 4 i (atom 3 a d)) bottom :=
    lt_trans (Choice.leftSmall 3
      (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d))) codeSmall
  have tailSmall : lt (atom 3 a (atom 4 i d)) bottom :=
    lt_trans (Choice.rightSmall 3
      (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d))) codeSmall
  exact pair_lt_pair headSmall (pair_lt_pair tailSmall envSmall)

/-- This is the degree-window consumer. A negative alias may lie
only in its own larger window. Both source points and the displayed
row are nevertheless covered by the fixed pre-mask record prefix. -/
theorem uniformWindowGuards
    (lowerJoint : ∀ q, lt q top → Joint h q)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (requested : M) :
    ∃ challenge, le requested challenge ∧
      ∀ p s, Mask h challenge p s →
      ∀ r i a d env majorKey targetKey,
        lt r top → Form a → WF d → Absent i a →
        Degree (atom 4 i (atom 3 a d)) r →
        Assignment.Admissible (names h) env →
        lt (pair (DistGeneral.code i a d) env) bottom →
        Key.Graph (num 0) env (atom 4 i (atom 3 a d)) majorKey →
        Key.Graph (num 0) env (atom 4 i d) targetKey →
        Windows.Source h p plan top majorKey →
        Windows.Source h s plan top targetKey →
        ¬ AtomicPrefix.Value a env := by
  obtain ⟨challenge,enough,ready⟩ :=
    uniformGuards lowerJoint (guardRecords bottom) requested
  refine ⟨challenge,enough,?_⟩
  intro p s source r i a d env majorKey targetKey
    smaller member wd fresh rank typed point majorGraph targetGraph positive negative
  obtain ⟨body,sourceEnv,window,marked,_,admitted,atDegree,_,atWindow,small,graph⟩ :=
    Windows.universalSource positive majorGraph rank
  have sourceSmall : lt (pair (atom 4 i body) sourceEnv) bottom :=
    lt_of_lt_of_le small
      (built.belowFirst (le_trans (.inl smaller) within) atWindow atBottom)
  obtain ⟨minorDegree,minorRank⟩ := KeyDegree.total (atom 4 i d)
  obtain ⟨other,otherEnv,otherWindow,otherMarked,_,otherAdmitted,
      _,otherLower,otherAtWindow,otherSmall,otherGraph⟩ :=
    Windows.universalSource negative targetGraph minorRank
  have negativeSmall : lt (pair (atom 4 i other) otherEnv) bottom :=
    lt_of_lt_of_le otherSmall
      (built.belowFirst (le_trans (.inl otherLower) within) otherAtWindow atBottom)
  have recordsRoom : lt bottom (guardRecords bottom) := fst_lt_pair _ _
  exact ready p s source r smaller
    i body sourceEnv majorKey i a d env i other otherEnv targetKey
    marked atDegree admitted (lt_trans sourceSmall recordsRoom) graph
    member wd fresh typed (recordBelow point) majorGraph
    otherMarked otherAdmitted (lt_trans negativeSmall recordsRoom)
    targetGraph otherGraph

#print axioms uniformGuards
#print axioms uniformWindowGuards
end LTF.RULES.RankTail.QuantifierFree
