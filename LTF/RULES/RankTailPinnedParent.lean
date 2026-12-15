import LTF.RULES.RankTailPinnedMinimal
import LTF.RULES.RankTailMinimalReach
import LTF.RULES.RankTailParentResponses

/-! Actual minimal pinned witnesses supply bounded cofinal parents.
The degree bound is derived from the original seed and the fixed
strict-r projections, then inherited through genuine minimal-mask
reachability. No bound on a later response mask is postulated. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS rootP rootS k old l base rows goalCut columns q chosen
  keyCut limit graph a d requested table p s childCode childEnv : M}
variable {anchor current : M}

local notation "Source" =>
  MinimalWitness h r seedP seedS rootP rootS k old l base rows goalCut columns q chosen
    keyCut limit graph a d
local notation "Original" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d
local notation "SyntaxBound" => S (add rootP rootS)

/-- Adding the two fixed strict-r projections to the original roots
does not raise their actual attained maximum degree. -/
theorem MinimalWitness.rootMaximum
    (source : Source requested table p s)
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (largest : SeedRanks.Maximum seedP seedS r) :
    SeedRanks.Maximum rootP rootS r := by
  obtain ⟨stage,beforeP,beforeS,u,v,large,above,goalRoom,windowRoom,box,
    minimal,bounded,keep,left,right,joint,atoms,history,record,positive,negative,
    ready,safe⟩ := source
  have projected {c e degree : M}
      (hit : mark a c e ∨ mark d c e) (rank : Degree c degree) :
      le degree r := by
    have member : RankSlice.Family r c :=
      hit.elim (fun yes => left.member (positive.forget yes))
        (fun no => right.member (negative.forget no))
    obtain ⟨formed,actual,other,small⟩ := member
    have same : degree = actual := KeyDegree.unique rank other
    exact .inl (same.symm ▸ small)
  constructor
  · obtain ⟨c,e,hit,rank⟩ := largest.1
    exact ⟨c,e,hit.imp
      (fun yes => (positiveRoots c e).mpr (.inl yes))
      (fun no => (negativeRoots c e).mpr (.inl no)),rank⟩
  · rintro degree ⟨c,e,hit,rank⟩
    rcases hit with yes | no
    · rcases (positiveRoots c e).mp yes with original | fixed
      · exact largest.member (.inl original) rank
      · exact projected (.inl fixed) rank
    · rcases (negativeRoots c e).mp no with original | fixed
      · exact largest.member (.inr original) rank
      · exact projected (.inr fixed) rank

/-- The actual failure remains at its original challenge stage.
Only its retained parent, actual update, and old tail response are
used at the smaller requested table cutoff. -/
theorem MinimalWitness.positiveParentAt
    (source : Source requested table p s)
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (largest : SeedRanks.Maximum seedP seedS r)
    (present : mark p childCode childEnv)
    (notRoot : ¬ mark rootP childCode childEnv) :
    ∃ tag head, lt head SyntaxBound ∧
      ParentResponses.At Source h r tag head childEnv requested table := by
  have roots := source.rootMaximum positiveRoots negativeRoots largest
  have saved := source
  obtain ⟨stage,beforeP,beforeS,u,v,large,above,goalRoom,windowRoom,box,
    minimal,bounded,keep,left,right,joint,atoms,history,record,positive,negative,
    ready,safe⟩ := source
  obtain ⟨out,i,body,degree,env,value,z,erased,broken,needed⟩ :=
    minimal.positiveParent present notRoot
  have included : Free.Includes out s p s :=
    ⟨fun c e hit => erased.forget _ hit,fun _ _ hit => hit⟩
  have marked := broken.originalParent included
  have below := minimal.universalDegree roots marked broken.1
  have small := minimal.parentSmall bounded marked
  obtain ⟨tag,parent⟩ := ParentResponses.fromBroken saved minimal.mask large
    included left right (joint.restrict large) broken needed below
  exact ⟨tag,atom 4 i body,small,parent⟩

theorem MinimalWitness.negativeParentAt
    (source : Source requested table p s)
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (largest : SeedRanks.Maximum seedP seedS r)
    (present : mark s childCode childEnv)
    (notRoot : ¬ mark rootS childCode childEnv) :
    ∃ tag head, lt head SyntaxBound ∧
      ParentResponses.At Source h r tag head childEnv requested table := by
  have roots := source.rootMaximum positiveRoots negativeRoots largest
  have saved := source
  obtain ⟨stage,beforeP,beforeS,u,v,large,above,goalRoom,windowRoom,box,
    minimal,bounded,keep,left,right,joint,atoms,history,record,positive,negative,
    ready,safe⟩ := source
  obtain ⟨out,i,body,degree,env,value,z,erased,broken,needed⟩ :=
    minimal.negativeParent present notRoot
  have included : Free.Includes p out p s :=
    ⟨fun _ _ hit => hit,fun c e hit => erased.forget _ hit⟩
  have marked := broken.originalParent included
  have below := minimal.universalDegree roots marked broken.1
  have small := minimal.parentSmall bounded marked
  obtain ⟨tag,parent⟩ := ParentResponses.fromBroken saved minimal.mask large
    included left right (joint.restrict large) broken needed below
  exact ⟨tag,atom 4 i body,small,parent⟩

/-- This hypothesis is a literal marked non-root child in each
cofinal actual response. A protected true table bit alone does not
supply it. The whole original history is retained in the output. -/
theorem cofinalParents
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (largest : SeedRanks.Maximum seedP seedS r)
    (cofinal : ∀ bound, ∃ cut table p s, le bound cut ∧
      Source cut table p s ∧ ExtendibleTables.Prefix anchor current table ∧
      ((mark p childCode childEnv ∧ ¬ mark rootP childCode childEnv) ∨
        (mark s childCode childEnv ∧ ¬ mark rootS childCode childEnv))) :
    ∀ bound, ∃ cut table tag head, le bound cut ∧ lt head SyntaxBound ∧
      ParentResponses.At Source h r tag head childEnv cut table ∧
      ExtendibleTables.Prefix anchor current table := by
  intro bound
  obtain ⟨cut,table,p,s,large,source,history,marked⟩ := cofinal bound
  rcases marked with yes | no
  · obtain ⟨tag,head,small,parent⟩ := source.positiveParentAt
      positiveRoots negativeRoots largest yes.1 yes.2
    exact ⟨cut,table,tag,head,large,small,parent,history⟩
  · obtain ⟨tag,head,small,parent⟩ := source.negativeParentAt
      positiveRoots negativeRoots largest no.1 no.2
    exact ⟨cut,table,tag,head,large,small,parent,history⟩

/-- Finite persistence is instantiated with the literal protected
witness predicate. Its degree bound is already discharged above. -/
theorem parentCompletion
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (largest : SeedRanks.Maximum seedP seedS r)
    (admitted : Assignment.Admissible (Tower.names h) childEnv)
    (cofinal : ∀ bound, ∃ cut table p s, le bound cut ∧
      Source cut table p s ∧ ExtendibleTables.Prefix anchor current table ∧
      ((mark p childCode childEnv ∧ ¬ mark rootP childCode childEnv) ∨
        (mark s childCode childEnv ∧ ¬ mark rootS childCode childEnv))) :
    ∃ i body degree, lt (atom 4 i body) SyntaxBound ∧
      LTF.LA2.Checker.WF body ∧ Degree (atom 4 i body) degree ∧ le degree r ∧
      ExtendibleTables.Extendible Original anchor current ∧
      ((ExtendibleTables.Extendible
          (ParentResponses.At Source h r (num 0) (atom 4 i body) childEnv) anchor current ∧
        RelativeResponses.Responds
          (ParentResponses.At Source h r (num 0) (atom 4 i body) childEnv)
          h anchor current i body childEnv) ∨
       (ExtendibleTables.Extendible
          (ParentResponses.At Source h r (num 1) (atom 4 i body) childEnv) anchor current ∧
        ∃ bound, ∀ cut table, le bound cut →
          ParentResponses.At Source h r (num 1) (atom 4 i body) childEnv cut table →
          ¬ mark table body childEnv)) := by
  obtain ⟨i,body,degree,small,formed,rank,room,sourceStable,branches⟩ :=
    ParentResponses.select
      (minimalWitnessDefined h r seedP seedS rootP rootS k old l base rows goalCut
        columns q chosen keyCut limit graph a d)
      (by
        intro p s smaller requested table below witness
        exact MinimalWitness.lower witness below) admitted
      (cofinalParents positiveRoots negativeRoots largest cofinal)
  refine ⟨i,body,degree,small,formed,rank,room,?_,branches⟩
  intro nextCut above
  obtain ⟨nextTable,member,history⟩ := sourceStable nextCut above
  obtain ⟨newP,newS,witness⟩ := member
  exact ⟨nextTable,MinimalWitness.original witness,history⟩

/-! Direct root versions. These use only the actual maximum of the
fixed root pair. In particular the stronger factory may set the
roots equal to the original seed before any projection is pinned. -/

theorem MinimalWitness.positiveParentAtRoot
    (source : Source requested table p s)
    (largest : SeedRanks.Maximum rootP rootS r)
    (present : mark p childCode childEnv)
    (notRoot : ¬ mark rootP childCode childEnv) :
    ∃ tag head, lt head SyntaxBound ∧
      ParentResponses.At Source h r tag head childEnv requested table := by
  have saved := source
  obtain ⟨stage,beforeP,beforeS,u,v,large,above,goalRoom,windowRoom,box,
    minimal,bounded,keep,left,right,joint,atoms,history,record,positive,negative,
    ready,safe⟩ := source
  obtain ⟨out,i,body,degree,env,value,z,erased,broken,needed⟩ :=
    minimal.positiveParent present notRoot
  have included : Free.Includes out s p s :=
    ⟨fun c e hit => erased.forget _ hit,fun _ _ hit => hit⟩
  have marked := broken.originalParent included
  have below := minimal.universalDegree largest marked broken.1
  have small := minimal.parentSmall bounded marked
  obtain ⟨tag,parent⟩ := ParentResponses.fromBroken saved minimal.mask large
    included left right (joint.restrict large) broken needed below
  exact ⟨tag,atom 4 i body,small,parent⟩

theorem MinimalWitness.negativeParentAtRoot
    (source : Source requested table p s)
    (largest : SeedRanks.Maximum rootP rootS r)
    (present : mark s childCode childEnv)
    (notRoot : ¬ mark rootS childCode childEnv) :
    ∃ tag head, lt head SyntaxBound ∧
      ParentResponses.At Source h r tag head childEnv requested table := by
  have saved := source
  obtain ⟨stage,beforeP,beforeS,u,v,large,above,goalRoom,windowRoom,box,
    minimal,bounded,keep,left,right,joint,atoms,history,record,positive,negative,
    ready,safe⟩ := source
  obtain ⟨out,i,body,degree,env,value,z,erased,broken,needed⟩ :=
    minimal.negativeParent present notRoot
  have included : Free.Includes p out p s :=
    ⟨fun _ _ hit => hit,fun c e hit => erased.forget _ hit⟩
  have marked := broken.originalParent included
  have below := minimal.universalDegree largest marked broken.1
  have small := minimal.parentSmall bounded marked
  obtain ⟨tag,parent⟩ := ParentResponses.fromBroken saved minimal.mask large
    included left right (joint.restrict large) broken needed below
  exact ⟨tag,atom 4 i body,small,parent⟩

/-- This hypothesis is a literal marked non-root child in each
cofinal actual response. A protected true table bit alone does not
supply it. The whole original history is retained in the output. -/
theorem cofinalParentsRoot
    (largest : SeedRanks.Maximum rootP rootS r)
    (cofinal : ∀ bound, ∃ cut table p s, le bound cut ∧
      Source cut table p s ∧ ExtendibleTables.Prefix anchor current table ∧
      ((mark p childCode childEnv ∧ ¬ mark rootP childCode childEnv) ∨
        (mark s childCode childEnv ∧ ¬ mark rootS childCode childEnv))) :
    ∀ bound, ∃ cut table tag head, le bound cut ∧ lt head SyntaxBound ∧
      ParentResponses.At Source h r tag head childEnv cut table ∧
      ExtendibleTables.Prefix anchor current table := by
  intro bound
  obtain ⟨cut,table,p,s,large,source,history,marked⟩ := cofinal bound
  rcases marked with yes | no
  · obtain ⟨tag,head,small,parent⟩ := source.positiveParentAtRoot largest yes.1 yes.2
    exact ⟨cut,table,tag,head,large,small,parent,history⟩
  · obtain ⟨tag,head,small,parent⟩ := source.negativeParentAtRoot largest no.1 no.2
    exact ⟨cut,table,tag,head,large,small,parent,history⟩

/-- Finite persistence is instantiated with the literal protected
witness predicate. Its degree bound is already discharged above. -/
theorem parentCompletionRoot
    (largest : SeedRanks.Maximum rootP rootS r)
    (admitted : Assignment.Admissible (Tower.names h) childEnv)
    (cofinal : ∀ bound, ∃ cut table p s, le bound cut ∧
      Source cut table p s ∧ ExtendibleTables.Prefix anchor current table ∧
      ((mark p childCode childEnv ∧ ¬ mark rootP childCode childEnv) ∨
        (mark s childCode childEnv ∧ ¬ mark rootS childCode childEnv))) :
    ∃ i body degree, lt (atom 4 i body) SyntaxBound ∧
      LTF.LA2.Checker.WF body ∧ Degree (atom 4 i body) degree ∧ le degree r ∧
      ExtendibleTables.Extendible Original anchor current ∧
      ((ExtendibleTables.Extendible
          (ParentResponses.At Source h r (num 0) (atom 4 i body) childEnv) anchor current ∧
        RelativeResponses.Responds
          (ParentResponses.At Source h r (num 0) (atom 4 i body) childEnv)
          h anchor current i body childEnv) ∨
       (ExtendibleTables.Extendible
          (ParentResponses.At Source h r (num 1) (atom 4 i body) childEnv) anchor current ∧
        ∃ bound, ∀ cut table, le bound cut →
          ParentResponses.At Source h r (num 1) (atom 4 i body) childEnv cut table →
          ¬ mark table body childEnv)) := by
  obtain ⟨i,body,degree,small,formed,rank,room,sourceStable,branches⟩ :=
    ParentResponses.select
      (minimalWitnessDefined h r seedP seedS rootP rootS k old l base rows goalCut
        columns q chosen keyCut limit graph a d)
      (by
        intro p s smaller requested table below witness
        exact MinimalWitness.lower witness below) admitted
      (cofinalParentsRoot largest cofinal)
  refine ⟨i,body,degree,small,formed,rank,room,?_,branches⟩
  intro nextCut above
  obtain ⟨nextTable,member,history⟩ := sourceStable nextCut above
  obtain ⟨newP,newS,witness⟩ := member
  exact ⟨nextTable,MinimalWitness.original witness,history⟩

#print axioms MinimalWitness.rootMaximum
#print axioms MinimalWitness.positiveParentAt
#print axioms MinimalWitness.negativeParentAt
#print axioms cofinalParents
#print axioms parentCompletion
#print axioms MinimalWitness.positiveParentAtRoot
#print axioms MinimalWitness.negativeParentAtRoot
#print axioms cofinalParentsRoot
#print axioms parentCompletionRoot
end LTF.RULES.RankTail.FiniteRefutation.Pinned
