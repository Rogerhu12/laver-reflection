import LTF.RULES.RankTailProjectedDemands
import LTF.RULES.RawFreeCases

/-! A new guard which is the selected universal major of one actual
raw clause is handled without changing the response prefix. Freshness
is transferred to distribution tails; real substitutions are read at
the updated assignment. This does not cover an arbitrary higher source
body or an arbitrary newly activated Boolean guard. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t i sourceBody sourceEnv : M}

theorem Responds.ofFreshPrefix {outer body env : M}
    (wf : WF body) (absent : Absent outer body)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair body env) k) (yes : mark t body env) :
    Responds h r seedP seedS k t outer body env := by
  intro value updated domain next
  obtain ⟨key,old⟩ := Key.total env body (num 0)
  obtain ⟨other,new⟩ := Key.total updated body (num 0)
  have same := Key.absentChange wf absent next.1 old new
  exact EventuallyTrue.sameKey (EventuallyTrue.ofPrefix small yes) wf wf
    typed (Assignment.preserves typed domain next.1) old (same.symm ▸ new)

/-- The outer update may change the replacement variable. Its actual
lookup value is used to instantiate the original selected response. -/
theorem Responds.instanceResponse
    (response : Responds h r seedP seedS k t i sourceBody sourceEnv)
    (formed : WF sourceBody)
    (sourceTyped : Assignment.Admissible (names h) sourceEnv)
    {outer x y a d env key : M}
    (root : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) key)
    (wf : WF a) (safe : Safe x y a) (run : Subst x y a d)
    (typed : Assignment.Admissible (names h) env)
    (alias : Key.Graph (num 0) env (atom 4 x a) key)
    (fresh : Absent outer (atom 4 x a)) :
    Responds h r seedP seedS k t outer d env := by
  have binders := Patch.sameBinder root alias
  subst x
  intro value updated domain next
  have updatedTyped := Assignment.preserves typed domain next.1
  obtain ⟨other,updatedGraph⟩ := Key.total updated (atom 4 i a) (num 0)
  have same := Key.absentChange (RawTree.wfAllIntro i wf) fresh
    next.1 alias updatedGraph
  have still : Key.Graph (num 0) updated (atom 4 i a) key :=
    same.symm ▸ updatedGraph
  obtain ⟨replacement,lookup⟩ := Diagonal.existsLookup updated y
  have inDomain := updatedTyped y replacement lookup
  obtain ⟨sourceUpdate,sourceNext⟩ := Choice.nextExists sourceEnv i replacement
  obtain ⟨bodyKey,bodyGraph,resultGraph⟩ :=
    Patch.instantiateAlias formed wf root still safe run lookup sourceNext
  exact EventuallyTrue.sameKey (response replacement sourceUpdate inDomain sourceNext)
    formed (RawTree.substWF wf run)
    (Assignment.preserves sourceTyped inDomain sourceNext.1)
    updatedTyped bodyGraph resultGraph

end LTF.RULES.RankTail.ResponsePrefixes

namespace LTF.RULES.RankTail.ProjectedDemands
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open ResponsePrefixes (Family Responds)
open ResponseSaturation (Good LeastFalse)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS rows nodes k t starts closed : M}

/-- No free variable is introduced by a checked distribution tail. -/
theorem distributionAbsent {outer i a b : M}
    (guardFresh : Absent i a)
    (majorFresh : Absent outer (atom 4 i (atom 3 a b))) :
    Absent outer (atom 3 a (atom 4 i b)) := by
  rcases RawTree.absentAllIff.mp majorFresh with same | body
  · subst i
    exact RawTree.absentImpIntro guardFresh (RawTree.absentAllBound outer b)
  · have children := RawTree.absentImp body
    exact RawTree.absentImpIntro children.1
      (RawTree.absentAllIntro i children.2)

/-- A selected false major controls the tail of any of its real raw
clauses under every fresh outer update. All responses continue the
same original prefix. The projected closure is used only for the
distribution case. -/
theorem wrappedClause
    (selected : LeastFalse closed t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (room : le nodes k)
    (closure : InternalHorn.Closed (Edge h rows k t) starts nodes closed)
    (healthy : ∀ point, bit closed point →
      lt point nodes ∧ Good h r seedP seedS k t point)
    {outer head tail env : M}
    (law : FiniteCut.Clause head tail)
    (row : FiniteCut.At rows head tail env)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair tail env) k)
    (graph : Key.Graph (num 0) env head selected.key)
    (fresh : Absent outer head) :
    Responds h r seedP seedS k t outer tail env := by
  have source := ResponseSaturation.Good.unpack (healthy _ selected.member).2
  rcases law with ⟨j,y,a,headEqual,wf,safe,sub⟩ |
    ⟨j,a,b,headEqual,tailEqual,wa,wb,absent⟩ |
    ⟨j,a,headEqual,tailEqual,wf⟩
  · subst head
    exact source.2.2.instanceResponse source.1 source.2.1
      selected.graph wf safe sub typed graph fresh
  · subst head tail
    have yes := distribution selected stable room closure healthy
      wa wb absent typed row small graph
    exact Responds.ofFreshPrefix
      (RawTree.wfImpIntro wa (RawTree.wfAllIntro j wb))
      (distributionAbsent absent fresh) typed small yes
  · subst head tail
    have binders := Patch.sameBinder selected.graph graph
    subst j
    by_cases same : outer = selected.binder
    · subst outer
      exact source.2.2.alias source.1 wf source.2.1 typed selected.graph graph
    · have absentBody := RawTree.absentAll (Ne.symm same) fresh
      have yes := ResponseSaturation.directDemand stable
        (healthy _ selected.member).2
        (.inr ⟨selected.binder,a,rfl,rfl,wf⟩)
        typed selected.graph graph small
      exact Responds.ofFreshPrefix wf absentBody typed small yes

#print axioms ResponsePrefixes.Responds.instanceResponse
#print axioms distributionAbsent
#print axioms wrappedClause
end LTF.RULES.RankTail.ProjectedDemands
