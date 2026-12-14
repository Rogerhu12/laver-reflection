import LTF.RULES.RankTailTop
import LTF.RULES.RankTailLocalize
import LTF.RULES.RankTailGen
import LTF.RULES.RankTailJoint

/-! General positive universal rank reduction from an actual force.
A real checked completion first turns the force into an original
positive source. The original source's body responses then construct
a new singleton at the universal's own rank. No positivity grammar
or arbitrary-history response cut is assumed. -/
namespace LTF.RULES.RankTail.PositiveForce
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h bound p s i a e degree : M}

/-- Every actual persistent source can be recertified as a positive
singleton with strictly lower body supports at every challenge. -/
theorem singleton
    (source : Live h p s)
    (marked : mark p (atom 4 i a) e)
    (rank : Degree (atom 4 i a) degree) :
    ∃ one, RankedLive h (S degree) one (num 0) ∧
      mark one (atom 4 i a) e ∧
      LocalForces one (num 0) (atom 4 i a) e True := by
  have wf := NormImages.wfAll (source.formed (.inl marked))
  have good (value : M) (domain : names h value)
      (updated : M) (next : Next e i value updated) (challenge : M) :
      ∃ u v, Mask h challenge u v ∧
        RankPersistent.Closed degree u v ∧ LocalForces u v a updated True := by
    obtain ⟨lowP,lowS,lower,forced⟩ :=
      positiveBody source marked rank domain next
    obtain ⟨u,v,mask,keep,closed⟩ := lower challenge
    exact ⟨u,v,mask,closed,forced.mono keep⟩
  obtain ⟨one,_,hit,forced,ranked⟩ := genLower wf rank good
  exact ⟨one,ranked,hit,forced⟩

/-- The sole completion input is at the old support rank. The output
uses the actual degree of the universal and an arbitrary WF body,
including mixed quantified formulas. -/
theorem rankCut
    (source : RankedLive h bound p s) (joint : Joint h bound)
    (forced : LocalForces p s (atom 4 i a) e True)
    (rank : Degree (atom 4 i a) degree)
    (typed : Assignment.Admissible (names h) e) :
    ∃ one, RankedLive h (S degree) one (num 0) ∧
      mark one (atom 4 i a) e ∧
      LocalForces one (num 0) (atom 4 i a) e True := by
  obtain ⟨table,actual⟩ :=
    localCompletion (fun cut => joint p s source cut) typed (S (atom 4 i a))
  exact singleton source.live (forced.universalOrigin actual) rank

#print axioms singleton
#print axioms rankCut
end LTF.RULES.RankTail.PositiveForce
