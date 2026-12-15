import LTF.RULES.RankTailPositiveCut
import LTF.RULES.RankBooleanSubst
import LTF.RULES.RankTailPositiveForce

/-! Actual safe substitution for the internally positive fragment.
The syntax theorem follows the original raw substitution graph.
The source theorem reads a genuine parent's response at the actual
lookup update, transports it by the proved value-key relation, and
constructs new ranked supports. It imposes no raw-code comparison
between the source body and its substituted result. -/
namespace LTF.RULES.RankTail.PositiveForm
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Safe Subst)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s x y a d e j b degree : M}

private theorem safeDefined (x y : M) : Definable (Safe x y) := by
  unfold Definable Safe
  exact app₂ (RawRec.runDef (M := M) B.Raw.safe)
    (dt_pair (dt_const x) (dt_pair (dt_const y) (dt_var 0)))
    (dt_const (num 1))

/-- All positive Boolean and universal depths are internal. A safe
substitution may increase the raw formula code without any bound. -/
theorem substitution (member : Form a) (safe : Safe x y a)
    (sub : Subst x y a d) : Form d := by
  let P := fun c : M => Form c → ∀ out, Safe x y c → Subst x y c out → Form out
  have dp : Definable P := by
    unfold Definable P
    exact dp_imp (app₁ defined (dt_var 0))
      (dp_all (dp_imp (app₁ (safeDefined x y) (dt_var 1))
        (dp_imp (app₂ (CodeMap.substDefined x y) (dt_var 1) (dt_var 0))
          (app₁ defined (dt_var 0)))))
  suffices P a from this member d safe sub
  apply strong_induction_on a dp
  intro c ih member out safe sub
  rcases view member with qf | ⟨i,body,rfl,child⟩ |
    ⟨left,right,rfl,first,second⟩ | ⟨left,right,rfl,first,second⟩
  · exact ofQuantifierFree (RankBoolean.substitution qf safe sub)
  · rcases RawTree.substAll sub with ⟨_,rfl⟩ | ⟨different,result,bodySub,rfl⟩
    · exact universal i child
    · have bodySafe := ((RawTree.safeAll safe).resolve_left different).2.1
      exact universal i
        (ih body (Choice.rightSmall 4 i body) child result bodySafe bodySub)
  · obtain ⟨middle,middleSub,rfl⟩ := RawTree.substNeg sub
    obtain ⟨newLeft,negativeRight,leftSub,rightSub,rfl⟩ := RawTree.substImp middleSub
    obtain ⟨newRight,bodySub,rfl⟩ := RawTree.substNeg rightSub
    have children := RawTree.safeImp (RawTree.safeNeg safe)
    exact conjunction
      (ih left (andSmall left right).1 first newLeft children.1 leftSub)
      (ih right (andSmall left right).2 second newRight
        (RawTree.safeNeg children.2) bodySub)
  · obtain ⟨negativeLeft,newRight,leftSub,rightSub,rfl⟩ := RawTree.substImp sub
    obtain ⟨newLeft,bodySub,rfl⟩ := RawTree.substNeg leftSub
    have children := RawTree.safeImp safe
    exact disjunction
      (ih left (orSmall left right).1 first newLeft
        (RawTree.safeNeg children.1) bodySub)
      (ih right (orSmall left right).2 second newRight children.2 rightSub)

/-- The completion premise is at the parent's strict degree. The
actual source need only be Live; all future bodies use their genuine
strict slices. The output is a new support for the result's own cut. -/
theorem instanceCut
    (source : Live h p s) (marked : mark p (atom 4 x a) e)
    (rank : Degree (atom 4 x a) r) (joint : Joint h r)
    (member : Form a) (safe : Safe x y a) (sub : Subst x y a d)
    (typed : Assignment.Admissible (names h) e) :
    ∃ u v, RankedLive h r u v ∧ LocalForces u v d e True := by
  have wa : WF a := formed member
  have wd : WF d := RawTree.substWF wa sub
  have large : le (num 16) r := universalDegreeLower rank
  obtain ⟨old,_,stable⟩ :=
    AtomicResponses.complete source joint large (num 0)
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup e y
  have domain : names h value := typed y value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists e x value
  have bodyResponse :
      RelativeResponses.EventuallyTrue
        (AtomicResponses.Family h r p s) (num 0) old a updated :=
    AtomicResponses.parentResponds (k := num 0) (t := old)
      marked rank typed value updated domain next
  obtain ⟨key,bodyGraph⟩ := Key.total updated a (num 0)
  obtain ⟨resultKey,resultGraph⟩ := Key.total e d (num 0)
  have same : key = resultKey :=
    Key.substituted wa safe sub ⟨value,lookup,next.1⟩ bodyGraph resultGraph
  have response :
      RelativeResponses.EventuallyTrue
        (AtomicResponses.Family h r p s) (num 0) old d e :=
    RelativeResponses.EventuallyTrue.sameKey (fun _ _ good => good)
      bodyResponse wa wd (Assignment.preserves typed domain next.1) typed
      bodyGraph (same.symm ▸ resultGraph)
  obtain ⟨resultDegree,resultRank⟩ := KeyDegree.total d
  have lower : RankSlice.Family r d :=
    ⟨wd,resultDegree,resultRank,KeyDegree.substitutedBelow wa safe sub rank resultRank⟩
  exact eventualCut (AtomicResponses.familyDefined h r p s)
    (AtomicResponses.familyClosed h r p s) (fun _ _ good => good)
    (substitution member safe sub) large lower typed stable response

/-- When the actual substituted result is itself universal, its new
force yields a genuine positive singleton at that universal's own
degree. Its body may have any internal positive depth. -/
theorem universalInstance
    (source : Live h p s) (marked : mark p (atom 4 x a) e)
    (rank : Degree (atom 4 x a) r) (joint : Joint h r)
    (member : Form a) (safe : Safe x y a)
    (sub : Subst x y a (atom 4 j b))
    (resultRank : Degree (atom 4 j b) degree)
    (typed : Assignment.Admissible (names h) e) :
    ∃ one, RankedLive h (S degree) one (num 0) ∧
      mark one (atom 4 j b) e ∧
      LocalForces one (num 0) (atom 4 j b) e True := by
  obtain ⟨u,v,lower,forced⟩ := instanceCut source marked rank joint member safe sub typed
  exact PositiveForce.rankCut lower joint forced resultRank typed

#print axioms substitution
#print axioms instanceCut
#print axioms universalInstance
end LTF.RULES.RankTail.PositiveForm
