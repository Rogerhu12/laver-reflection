import LTF.RULES.RankTailWindowJoint
import LTF.RULES.RankTailWindowSources
import LTF.RULES.RankTailAtomicKey

/-! Prepare one challenge that separates the queried source keys
of any subsequent closed-rank mask. The body-query prefix is fixed
by queryBox before invoking the lower joint hypotheses. -/
namespace LTF.RULES.RankTail.Windows
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h r cut bound b p s : M}

def Separated (h cut p s : M) :=
  ∀ c e d f key, lt (pair c e) cut → lt (pair d f) cut →
    Assignment.Admissible (names h) e → Assignment.Admissible (names h) f →
    Key.Graph (num 0) e c key → Key.Graph (num 0) f d key →
    mark p c e → mark s d f → False

theorem separateMask (box : Box cut bound)
    (large : le (prefixWitnessLimit cut) b)
    (ready : ∀ q, lt q r → ∀ u v, Mask h b u v → RankPersistent.Closed q u v →
      ∃ t, GlobalFiniteTable h u v bound t)
    (source : Mask h b p s) (closed : RankPersistent.Closed r p s) :
    Separated h cut p s := by
  intro c e d f key first second admittedLeft admittedRight leftGraph rightGraph yes no
  obtain ⟨i,a,shape | shape | shape⟩ := source.leaf (.inl yes)
  · exact atomicKeyConflict source source ⟨i,a,.inl shape⟩
      leftGraph rightGraph yes no
  · exact atomicKeyConflict source source ⟨i,a,.inr shape⟩
      leftGraph rightGraph yes no
  · subst c
    obtain ⟨scope,bodyKey,rfl,_,_⟩ := leftGraph.all
    obtain ⟨body,otherScope,shape,_,_⟩ := rightGraph.outputAll
    subst d
    obtain ⟨_,q,degree,lower⟩ := closed (atom 4 i a) e (.inl yes)
    have rightParts := sourcePointParts second
    have enough : le (witnessLimit f body) b :=
      le_trans (witnessLimitBelow (.inl rightParts.2.2) (.inl rightParts.2.1)) large
    obtain ⟨queries⟩ := reduce
      (fun x selected left right nextLeft nextRight =>
        (box i a body e f first second x selected left right nextLeft nextRight).2)
      enough source source admittedLeft admittedRight yes no
      leftGraph rightGraph degree
    have lowerMask := source.clip queries.positiveSlice queries.negativeSlice
    have lowerClosed := RankPersistent.closed queries.positiveSlice queries.negativeSlice
    obtain ⟨table,good⟩ := ready q lower queries.leftYes queries.leftNo lowerMask lowerClosed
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
    exact queries.jointConflict good own other

/-- The same b works for every later response mask. Its numeric
size is independent of the response codes p and s. -/
theorem prepareSeparation (lowerJoint : ∀ q, lt q r → Joint h q)
    (cut requested : M) :
    ∃ b, le requested b ∧
      ∀ p s, Mask h b p s → RankPersistent.Closed r p s → Separated h cut p s := by
  obtain ⟨bound,box⟩ := queryBox cut
  obtain ⟨b,enough,ready⟩ := uniformBound lowerJoint bound
    (add requested (prefixWitnessLimit cut))
  have large : le (prefixWitnessLimit cut) b :=
    le_trans (le_add_left requested (prefixWitnessLimit cut)) enough
  exact ⟨b,le_trans (le_add_right requested (prefixWitnessLimit cut)) enough,
    fun p s source closed => separateMask box large ready source closed⟩

theorem Separated.windowSources {seed plan top n start bottom key : M}
    (separated : Separated h bottom p s)
    (built : Plan (Cover seed) n start plan) (within : le top n)
    (first : Diagonal.Lookup plan (num 0) bottom)
    (positive : Source h p plan top key) (negative : Source h s plan top key) : False := by
  obtain ⟨c,e,q,window,yes,_,admitted,_,lower,read,small,leftGraph⟩ := positive
  obtain ⟨d,f,t,other,no,_,otherAdmitted,_,otherLower,otherRead,otherSmall,rightGraph⟩ := negative
  have leftRoom := built.belowFirst (le_trans (.inl lower) within) read first
  have rightRoom := built.belowFirst (le_trans (.inl otherLower) within) otherRead first
  exact separated c e d f key
    (lt_of_lt_of_le small leftRoom) (lt_of_lt_of_le otherSmall rightRoom)
    admitted otherAdmitted leftGraph rightGraph yes no

#print axioms separateMask
#print axioms prepareSeparation
#print axioms Separated.windowSources
end LTF.RULES.RankTail.Windows
