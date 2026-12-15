import LTF.RULES.RankTailSourceFailure
import LTF.RULES.RankTailParentCatalogue
import LTF.RULES.RankTailEssentialPath

/-! Source failures at actual binder responses. Negative source
failures have an actual selector counterquery. Positive source
failures need a supplied body counterquery: a false universal bit
alone has no such consequence. Both consumers retain one joint
table and one original Mask throughout. -/
namespace LTF.RULES.RankTail.SourceFailure
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s r i body e value updated cut t tableP tableS : M}

/-- All selected updates are bounded before choosing the actual
Mask, its negative witness, or the table. -/
theorem negativeQueryBox (i body e : M) :
    ∃ cut, lt (pair (atom 4 i body) e) cut ∧
      ∀ value updated, chart selector i body e value →
        Next e i value updated → lt (pair (atom 4 i body) updated) cut := by
  obtain ⟨updates,bounded⟩ := nextValueBound e i (witnessLimit e body)
  refine ⟨pair (S (atom 4 i body)) (add (S e) updates),?_,?_⟩
  · exact pair_lt_pair (lt_succ_self _)
      (lt_of_lt_of_le (lt_succ_self e) (le_add_right (S e) updates))
  · intro value updated selected next
    exact pair_lt_pair (lt_succ_self _)
      (lt_of_lt_of_le (bounded value updated (selectorSmall selected) next)
        (le_add_left (S e) updates))

private theorem selfAt
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (formed : LA2.Checker.WF body)
    (typed : Assignment.Admissible (names h) updated)
    (small : lt (pair (atom 4 i body) updated) cut)
    (yes : mark t (atom 4 i body) updated) : mark t body updated := by
  obtain ⟨row,actual,matching⟩ := logical.1 (atom 4 i body) updated typed small
  have top := lt_succ_self (atom 4 i body)
  have headBit := (matching (atom 4 i body) top).mpr yes
  have bodyBit := actual.2.2.2.2.1 i body formed top headBit
  exact (matching body (lt_trans (Choice.rightSmall 4 i body) top)).mp bodyBit

/-- The positive branch is consumed only at a real permitted update
where the same table actually makes the body false. -/
theorem positiveAt
    (source : Mask h b p s) (positive : mark p (atom 4 i body) e)
    (rank : Degree (atom 4 i body) r)
    (typed : Assignment.Admissible (names h) e)
    (domain : names h value)
    (allowed : lt value b ∨ chart selector i body e value)
    (next : Next e i value updated)
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (atoms : Coded.TableAtoms h cut t)
    (point : lt (pair body updated) cut)
    (failed : ¬ mark t body updated) :
    ∃ j a degree, Degree (atom 4 j a) degree ∧ lt degree r ∧
      lt (pair (atom 4 j a) updated) cut ∧
      Lost p s t (atom 4 j a) updated ∧
      Dependency.Edge h b p s (pair (atom 4 i body) e)
        (pair (atom 4 j a) updated) := by
  obtain ⟨actual,step,forced⟩ :=
    ((source (atom 4 i body) e (.inl positive)).2.2.2
      i body r rfl rank).1 positive value allowed domain
  have same : actual = updated := Choice.nextUnique step next
  subst actual
  have bad : ¬ (mark t body updated ↔ True) :=
    fun reading => failed (reading.mpr trivial)
  obtain ⟨j,a,degree,small,inside,childRank,lower,lost⟩ :=
    universalCounter forced source logical atoms
      (Assignment.preserves typed domain next.1) point bad
  have member : RankSlice.Family r (atom 4 j a) :=
    ⟨source.formed lost.marked,degree,childRank,lower⟩
  exact ⟨j,a,degree,childRank,lower,inside,lost,
    i,body,r,e,value,updated,atom 4 j a,rfl,rfl,rank,
    ⟨domain,.inl ⟨positive,allowed⟩⟩,next,lost.marked,member,small⟩

/-- A negative source read true yields a real counterquery without
any reverse-universal assumption. The original source and its
updated universal have the same value key, and checked self gives
the conflicting body value in this same table. -/
theorem negativeAt
    (source : Mask h b p s) (negative : mark s (atom 4 i body) e)
    (rank : Degree (atom 4 i body) r)
    (typed : Assignment.Admissible (names h) e)
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (atoms : Coded.TableAtoms h cut t)
    (point : lt (pair (atom 4 i body) e) cut)
    (coverage : ∀ value updated, chart selector i body e value →
      Next e i value updated → lt (pair (atom 4 i body) updated) cut)
    (failed : mark t (atom 4 i body) e) :
    ∃ value updated j a degree, names h value ∧
      chart selector i body e value ∧ Next e i value updated ∧
      Degree (atom 4 j a) degree ∧ lt degree r ∧
      lt (pair (atom 4 j a) updated) cut ∧
      Lost p s t (atom 4 j a) updated ∧
      Dependency.Edge h b p s (pair (atom 4 i body) e)
        (pair (atom 4 j a) updated) := by
  have formed := source.formed (.inr negative)
  have bodyWF := NormImages.wfAll formed
  obtain ⟨value,domain,selected,updated,next,forced⟩ :=
    ((source (atom 4 i body) e (.inr negative)).2.2.2
      i body r rfl rank).2 negative
  have within := coverage value updated selected next
  have admitted := Assignment.preserves typed domain next.1
  obtain ⟨key,original⟩ := Key.total e (atom 4 i body) (num 0)
  have changed := ParentCatalogue.atChild bodyWF next original
  have yes : mark t (atom 4 i body) updated :=
    (logical.2 (atom 4 i body) e (atom 4 i body) updated key
      point within formed formed typed admitted original changed).mp failed
  have bodyTrue := selfAt logical bodyWF admitted within yes
  have bad : ¬ (mark t body updated ↔ False) :=
    fun reading => reading.mp bodyTrue
  have bodyPoint := MultiArchiveMax.pointSmall
    (.inl (Choice.rightSmall 4 i body)) within
  obtain ⟨j,a,degree,small,inside,childRank,lower,lost⟩ :=
    universalCounter forced source logical atoms admitted bodyPoint bad
  have member : RankSlice.Family r (atom 4 j a) :=
    ⟨source.formed lost.marked,degree,childRank,lower⟩
  exact ⟨value,updated,j,a,degree,domain,selected,next,childRank,lower,
    inside,lost,i,body,r,e,value,updated,atom 4 j a,rfl,rfl,rank,
    ⟨domain,.inr ⟨negative,selected⟩⟩,next,lost.marked,member,small⟩

/-- A failed signed point has the proved signed ancestry in a
minimal Mask. Only this endpoint is claimed to fail in the given
table; ancestor truth values are not changed or inferred. -/
theorem Lost.seedPath {seedP seedS oldP oldS c f : M}
    (lost : Lost p s t c f)
    (minimal : MinimalMask.Minimal h b seedP seedS oldP oldS p s) :
    ∃ point length trace root,
      ((point = EssentialGraph.plus c f ∧ mark p c f ∧ ¬ mark t c f) ∨
        (point = EssentialGraph.minus c f ∧ mark s c f ∧ mark t c f)) ∧
      Diagonal.Lookup trace (num 0) point ∧ Diagonal.Lookup trace length root ∧
      EssentialGraph.Marked seedP seedS root ∧
      ∀ j, lt j length → ∃ parent child,
        Diagonal.Lookup trace j child ∧ Diagonal.Lookup trace (S j) parent ∧
        EssentialGraph.Marked p s parent ∧ EssentialGraph.Marked p s child ∧
        EssentialGraph.Step h b p s parent child := by
  rcases lost with yes | no
  · have marked : EssentialGraph.Marked p s (EssentialGraph.plus c f) :=
      ⟨c,f,.inl ⟨rfl,yes.1⟩⟩
    obtain ⟨length,trace,root,first,last,seed,steps⟩ :=
      EssentialGraph.traced minimal marked
    exact ⟨EssentialGraph.plus c f,length,trace,root,
      .inl ⟨rfl,yes⟩,first,last,seed,steps⟩
  · have marked : EssentialGraph.Marked p s (EssentialGraph.minus c f) :=
      ⟨c,f,.inr ⟨rfl,no.1⟩⟩
    obtain ⟨length,trace,root,first,last,seed,steps⟩ :=
      EssentialGraph.traced minimal marked
    exact ⟨EssentialGraph.minus c f,length,trace,root,
      .inr ⟨rfl,no⟩,first,last,seed,steps⟩

#print axioms negativeQueryBox
#print axioms positiveAt
#print axioms negativeAt
#print axioms Lost.seedPath
end LTF.RULES.RankTail.SourceFailure
