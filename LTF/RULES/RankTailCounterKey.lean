import LTF.RULES.KeyFreeSupport
import LTF.RULES.RankTailLowPinnedEscape
import LTF.RULES.RankTailUpdatedObstruction

/-! A false reading of an actual positive source body cannot use a
value already present in its source assignment. A lower logical
failure after that update has a key with no representative at the
original assignment. The candidate and Mask are unchanged. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z b q window seed n start bottom : M}
variable {i body env key value updated : M}

theorem Candidate.bodyCounterEscapes
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b)
    (earlier : ∀ j, lt j q → MajorWindow.Valid (Terminal z) h plan j)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) env (atom 4 i body) key)
    (rank : Degree (atom 4 i body) q)
    (small : lt (pair (atom 4 i body) env) window)
    (domain : names h value) (next : Next env i value updated)
    (denied : ¬ Truncate.Read (Terminal z) body updated) :
    ¬ chart selector i body env value ∧
      ∀ name, ¬ Lookup env name value := by
  have escaped : ¬ chart selector i body env value := by
    intro selected
    obtain ⟨otherBody,otherEnv,otherUpdate,wf,otherHead,otherNext,yes⟩ :=
      candidate.sourceAtSelector source built within atBottom large
        earlier atWindow origin head rank small domain selected
    obtain ⟨bodyKey,left,right⟩ :=
      _root_.LTF.RULES.RankTail.releaseHeads wf otherHead head otherNext next
    exact denied ((Truncate.readAt right).mpr ((Truncate.readAt left).mp yes))
  exact ⟨escaped,fun name lookup =>
    escaped (Tower.available i body env name value lookup)⟩

/-- The source code on the right is arbitrary. This excludes all
same-key aliases at the old assignment, rather than only the old
spelling of the failing clause. -/
theorem updatedKeyNotOriginal {code newKey : M}
    (formed : WF code)
    (free : Runs B.Raw.free (pair i code) (num 1))
    (next : Next env i value updated)
    (notOriginal : ∀ name, ¬ Lookup env name value)
    (newGraph : Key.Graph (num 0) updated code newKey) :
    ∀ oldCode, ¬ Key.Graph (num 0) env oldCode newKey := by
  intro oldCode oldGraph
  obtain ⟨name,_,_,lookup⟩ :=
    Key.freeLookup formed newGraph oldGraph
      (fun hit => not_lt_zero _ (Names.bit_lt hit)) free next.1.1
  exact notOriginal name lookup

/-- Consume a genuine positive marker and a concrete lower failure
from its actual response. The returned full clause has no key alias
at the original source assignment. Its window index is retained
separately, including the self case. -/
theorem Candidate.logicalNewKey {degree : M}
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b)
    (first : LocalObstruction.Window.First (Terminal z) h plan top)
    (marked : mark p (atom 4 i body) env)
    (rank : Degree (atom 4 i body) first.degree)
    (atWindow : Lookup plan first.degree window)
    (point : lt (pair (atom 4 i body) env) window)
    (typed : Assignment.Admissible (names h) env)
    (domain : names h value) (next : Next env i value updated)
    (denied : ¬ Truncate.Read (Terminal z) body updated)
    (below : lt degree first.degree)
    (fault : LocalObstruction.LogicalFault (Terminal z) updated (S body) degree) :
    ∃ index head tail newKey,
      lt index (S body) ∧
      (index = atom 3 head tail ∨ index = head) ∧
      FiniteCut.Clause head tail ∧ Degree head degree ∧
      Truncate.Read (Terminal z) head updated ∧
      ¬ Truncate.Read (Terminal z) tail updated ∧
      Runs B.Raw.free (pair i (atom 3 head tail)) (num 1) ∧
      Key.Graph (num 0) updated (atom 3 head tail) newKey ∧
      ∀ oldCode, ¬ Key.Graph (num 0) env oldCode newKey := by
  have sourceWF : WF (atom 4 i body) := (source _ _ (.inl marked)).1
  obtain ⟨sourceKey,sourceGraph⟩ := Key.total env (atom 4 i body) (num 0)
  have origin := Windows.sourceAt marked sourceWF typed rank first.below
    atWindow point sourceGraph
  have escaped := candidate.bodyCounterEscapes source built within atBottom large
    first.earlier atWindow origin sourceGraph rank point domain next denied
  obtain ⟨index,head,tail,indexSmall,indexShape,law,headRank,yes,no,free⟩ :=
    LocalObstruction.Window.First.dependentAfterSource (terminalDefined z)
      first built within atWindow point typed next.1 below fault
  obtain ⟨j,a,shape,wf⟩ := law.universalHead
  have headWF : WF head := shape.symm ▸ RawTree.wfAllIntro j wf
  have tailWF : WF tail := RankBoolean.formed (law.lower headRank)
  obtain ⟨newKey,newGraph⟩ := Key.total updated (atom 3 head tail) (num 0)
  have noOld := updatedKeyNotOriginal (RawTree.wfImpIntro headWF tailWF)
    free next escaped.2 newGraph
  exact ⟨index,head,tail,newKey,indexSmall,indexShape,law,headRank,
    yes,no,free,newGraph,noOld⟩

#print axioms Candidate.bodyCounterEscapes
#print axioms updatedKeyNotOriginal
#print axioms Candidate.logicalNewKey
end LTF.RULES.RankTail.Coded
