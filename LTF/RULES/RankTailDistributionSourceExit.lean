import LTF.RULES.RankTailLocalObstruction
import LTF.RULES.RankTailFiniteMarked

/-! A fresh distribution guard in a proposed reading is tested
against two genuine source signs in the same actual mask. The
negative target supplies the actual selector value. At that one
value, either its negative body is read incorrectly, or the positive
major's body is read incorrectly. The local obstruction theorem then
returns a concrete lower-degree failure at one of those two queries.

No false universal bit is converted into a negative source, and the
fresh guard is never added to a mask as a positive assertion. -/
namespace LTF.RULES.RankTail.LocalObstruction
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next chart)
open Tower (names selector)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h challenge p s r i body sourceEnv chosen cut bound : M}

/-- A smaller negative-target obstruction remains an actual strict
major obstruction; the assignment and raw cutoff are unchanged. -/
private theorem raiseExit {q c e : M} (below : lt q r)
    (exit : SignFault P p s q e (S c) ∨ Nonempty (LeastFault P e (S c) q)) :
    SignFault P p s r e (S c) ∨ Nonempty (LeastFault P e (S c) r) := by
  rcases exit with signed | packed
  · rcases signed with ⟨d,small,member,sign⟩
    exact .inl ⟨d,small,member.mono (.inl below),sign⟩
  · rcases packed with ⟨fault⟩
    exact .inr ⟨⟨fault.degree,lt_trans fault.below below,fault.failed,fault.least⟩⟩

/-- Both updates are bounded by the box fixed before the mask.
All three spellings may differ: the asserted positive parent, the
displayed distribution rule, and the asserted negative target.
Every returned logical fault has degree strictly below the actual
positive parent's degree, in the same proposed reading. -/
theorem distributionSourceExit
    {j k a d env negativeBody negativeEnv targetKey : M}
    (predicate : Definable P)
    (box : Windows.Box cut bound)
    (large : le (prefixWitnessLimit cut) challenge)
    (source : Mask h challenge p s)
    (positive : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) r)
    (sourceTyped : Assignment.Admissible (names h) sourceEnv)
    (sourceSmall : lt (pair (atom 4 i body) sourceEnv) cut)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) chosen)
    (wa : WF a) (wd : WF d) (fresh : Absent j a)
    (alias : Key.Graph (num 0) env (atom 4 j (atom 3 a d)) chosen)
    (negative : mark s (atom 4 k negativeBody) negativeEnv)
    (negativeTyped : Assignment.Admissible (names h) negativeEnv)
    (negativeSmall : lt (pair (atom 4 k negativeBody) negativeEnv) cut)
    (target : Key.Graph (num 0) env (atom 4 j d) targetKey)
    (negativeGraph : Key.Graph (num 0) negativeEnv
      (atom 4 k negativeBody) targetKey)
    (atomic : ∀ f, Assignment.Admissible (names h) f → Truncate.AtomicAt P f)
    (condition : Truncate.Read P a env) :
    ∃ value sourceUpdate negativeUpdate,
      names h value ∧ chart selector k negativeBody negativeEnv value ∧
      Next sourceEnv i value sourceUpdate ∧
      Next negativeEnv k value negativeUpdate ∧
      lt (pair body sourceUpdate) bound ∧
      lt (pair negativeBody negativeUpdate) bound ∧
      ((SignFault P p s r sourceUpdate (S body) ∨
          Nonempty (LeastFault P sourceUpdate (S body) r)) ∨
        (SignFault P p s r negativeUpdate (S negativeBody) ∨
          Nonempty (LeastFault P negativeUpdate (S negativeBody) r))) := by
  have firstBinder := Patch.sameBinder root alias
  subst j
  have secondBinder := Patch.sameBinder target negativeGraph
  subst k
  have formed : WF body := NormImages.wfAll (source.formed (.inl positive))
  have negativeWF : WF negativeBody := NormImages.wfAll (source.formed (.inr negative))
  obtain ⟨majorDegree,majorRank⟩ := KeyDegree.total (atom 4 i (atom 3 a d))
  have majorEqual := Key.measureCoincide (RawTree.wfAllIntro i formed)
    root alias rank majorRank
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i d)
  obtain ⟨negativeDegree,negativeRank⟩ := KeyDegree.total (atom 4 i negativeBody)
  have negativeEqual := Key.measureCoincide (RawTree.wfAllIntro i wd)
    target negativeGraph targetRank negativeRank
  have below : lt negativeDegree r := by
    have small := DistRank.targetBelow majorRank targetRank
    rwa [← majorEqual,negativeEqual] at small
  obtain ⟨value,domain,selected,negativeUpdate,negativeNext,negativeForce⟩ :=
    ((source (atom 4 i negativeBody) negativeEnv (.inr negative)).2.2.2
      i negativeBody negativeDegree rfl negativeRank).2 negative
  obtain ⟨sourceUpdate,sourceNext⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨aliasUpdate,aliasNext⟩ := Choice.nextExists env i value
  have limits := box i body negativeBody sourceEnv negativeEnv sourceSmall negativeSmall
    value selected sourceUpdate negativeUpdate sourceNext negativeNext
  have positiveTyped := Assignment.preserves sourceTyped domain sourceNext.1
  have counterTyped := Assignment.preserves negativeTyped domain negativeNext.1
  refine ⟨value,sourceUpdate,negativeUpdate,domain,selected,sourceNext,negativeNext,
    limits.2.1,limits.2.2,?_⟩
  by_cases readCounter : Truncate.Read P negativeBody negativeUpdate
  · obtain ⟨bodyDegree,bodyRank⟩ := KeyDegree.total negativeBody
    have lower : RankBoolean.Hull negativeDegree negativeBody :=
      RankBoolean.base ⟨negativeWF,bodyDegree,bodyRank,
        KeyDegree.forallBody negativeWF negativeRank bodyRank⟩
    have exit := tailExit predicate (atomic negativeUpdate counterTyped) lower
      negativeForce (fun reading => reading.mp readCounter)
    exact .inr (raiseExit below exit)
  · obtain ⟨bodyKey,sourceBodyGraph,aliasBodyGraph⟩ :=
      _root_.LTF.RULES.RankTail.releaseHeads formed root alias sourceNext aliasNext
    obtain ⟨counterKey,targetBodyGraph,negativeBodyGraph⟩ :=
      _root_.LTF.RULES.RankTail.releaseHeads wd target negativeGraph aliasNext negativeNext
    have conditionAtUpdate : Truncate.Read P a aliasUpdate :=
      (Truncate.fresh wa fresh aliasNext.1).mp condition
    have sourceFalse : ¬ Truncate.Read P body sourceUpdate := by
      intro yes
      have whole : Truncate.Read P (atom 3 a d) aliasUpdate :=
        (Truncate.readAt aliasBodyGraph).mpr ((Truncate.readAt sourceBodyGraph).mp yes)
      have result : Truncate.Read P d aliasUpdate :=
        (Truncate.implication predicate a d aliasUpdate).mp whole conditionAtUpdate
      exact readCounter
        ((Truncate.readAt negativeBodyGraph).mpr ((Truncate.readAt targetBodyGraph).mp result))
    exact .inl (positiveExit source positive rank
      (.inl (lt_of_lt_of_le limits.1 large)) domain sourceNext
      predicate (atomic sourceUpdate positiveTyped) sourceFalse)

#print axioms distributionSourceExit
end LTF.RULES.RankTail.LocalObstruction
