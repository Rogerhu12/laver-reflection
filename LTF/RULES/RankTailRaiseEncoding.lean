import LTF.RULES.RankTailFiniteObstruction
import LTF.RULES.RankTailWindowRecode

/-! Read an actually encoded critical change in the exact finite
observations used by the prefix maximum. Strict truncation must leave
the changed degree below its boundary. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h k t u q chosen columns p plan top boundary root rootEnv : M}

def Visible (h k key : M) :=
  ∃ c e, WF c ∧ Assignment.Admissible (names h) e ∧
    lt (pair c e) k ∧ Key.Graph (num 0) e c key

/-- Visibility is determined by the original query prefix; it does
not depend on either candidate truth value. -/
theorem valuedReading (predicate : Definable P) {key : M}
    (universal : Truncate.Universal key)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k → (mark t c e ↔ Truncate.Read P c e)) :
    Valued h k t key ↔ Visible h k key ∧ P key := by
  obtain ⟨i,a,shape⟩ := universal
  have leaf : Free.Leaf key := ⟨Key.boundKey i,a,.inr (.inr shape)⟩
  constructor
  · rintro ⟨c,e,wf,typed,small,graph,yes⟩
    exact ⟨⟨c,e,wf,typed,small,graph⟩,
      (BooleanValue.truthLeaf predicate leaf).mp
        ((Truncate.readAt graph).mp ((matching c e wf typed small).mp yes))⟩
  · rintro ⟨⟨c,e,wf,typed,small,graph⟩,yes⟩
    exact ⟨c,e,wf,typed,small,graph,
      (matching c e wf typed small).mpr
        ((Truncate.readAt graph).mpr
          ((BooleanValue.truthLeaf predicate leaf).mpr yes))⟩

theorem truncatedObservation {Q : M → Prop} {degree key : M}
    (atDegree : Coded.UniversalAt degree key) (inside : lt degree boundary) :
    Truncate.Terminal Q boundary key ↔ Q key := by
  obtain ⟨c,e,wf,graph,rank⟩ := atDegree.2
  exact ⟨fun yes => yes.1,
    fun yes => ⟨yes,.inr ⟨c,e,degree,wf,graph,rank,inside⟩⟩⟩

/-- Once the changed reading is an actual table, its observation
improvement follows from the exact code equality. No later prefix
choice or fresh truth assignment is inserted in this comparison. -/
theorem encodedRaise
    (predicate : Definable P) (formed : WF root)
    (rank : Degree root q) (graph : Key.Graph (num 0) rootEnv root chosen)
    (universal : Truncate.Universal chosen)
    (visible : Visible h k chosen) (room : lt q boundary)
    (oldReading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k → (mark t c e ↔ Truncate.Read P c e))
    (newReading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k →
      (mark u c e ↔ Truncate.Read
        (Truncate.Terminal (WindowPatch.Terminal P h p plan top q chosen) boundary) c e)) :
    Raises h k columns q chosen t u := by
  let New := WindowPatch.Terminal P h p plan top q chosen
  have dp : Definable New :=
    WindowPatch.terminalDefined predicate h p plan top q chosen
  have oldValue {degree key : M} (atDegree : Coded.UniversalAt degree key) :
      Valued h k t key ↔ Visible h k key ∧ P key :=
    valuedReading predicate atDegree.1 oldReading
  have newValue {degree key : M} (atDegree : Coded.UniversalAt degree key)
      (inside : lt degree boundary) :
      Valued h k u key ↔ Visible h k key ∧ New key :=
    (valuedReading (Truncate.terminalDefined dp boundary)
      atDegree.1 newReading).trans
      (and_congr Iff.rfl (truncatedObservation atDegree inside))
  refine ⟨?_,?_,?_⟩
  · intro a b lower _ atDegree
    obtain ⟨c,e,wf,other,otherRank⟩ := atDegree.2
    have different : b ≠ chosen := by
      intro equal
      have same := Key.measureCoincide formed graph (equal ▸ other) rank otherRank
      rw [← same] at lower
      exact lt_irrefl _ lower
    have low : Patch.Low q b :=
      (Patch.lowAt wf other otherRank).mpr (.inl lower)
    have agree : New b ↔ P b := by
      constructor
      · rintro (⟨yes,_⟩ | equal)
        · exact yes
        · exact (different equal).elim
      · exact fun yes => .inl ⟨yes,.inr (.inl low)⟩
    exact (oldValue atDegree).trans
      ((and_congr Iff.rfl agree.symm).trans
        (newValue atDegree (lt_trans lower room)).symm)
  · intro b _ atDegree yes
    obtain ⟨seen,old⟩ := (oldValue atDegree).mp yes
    obtain ⟨c,e,wf,other,otherRank⟩ := atDegree.2
    have low : Patch.Low q b :=
      (Patch.lowAt wf other otherRank).mpr (le_refl q)
    exact (newValue atDegree room).mpr ⟨seen,.inl ⟨old,.inr (.inl low)⟩⟩
  · have atDegree : Coded.UniversalAt q chosen :=
      ⟨universal,root,rootEnv,formed,graph,rank⟩
    exact (newValue atDegree room).mpr ⟨visible,.inr rfl⟩

#print axioms valuedReading
#print axioms truncatedObservation
#print axioms encodedRaise
end LTF.RULES.RankTail.ResponsePrefixes
