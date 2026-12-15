import LTF.RULES.RankTailResponseMinimum
import LTF.RULES.RankTailPinnedExclusion
import LTF.RULES.RawFreeCases
import LTF.RULES.DistRank

/-! The least response point ranges over actual histories of one
fixed pinned family. Its original priority and chosen key stay fixed. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]

abbrev Minimum (h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph positive negative : M) :=
  RelativeResponses.Minimum
    (Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph positive negative) h k l base

variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph positive negative : M}

local notation "FamilyHere" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph positive negative

local notation "MinimumHere" =>
  Minimum h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph positive negative

/-- The original pinned key responds at each actual bound update;
its self clause belongs to the same family's simultaneous own rows. -/
theorem selectedResponds {i body env historyCut history : M}
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (root : Key.Graph (num 0) env (atom 4 i body) chosen) :
    RelativeResponses.Responds FamilyHere h historyCut history i body env := by
  intro value updated domain next
  have updatedTyped := Assignment.preserves typed domain next.1
  obtain ⟨other,updatedGraph⟩ := Key.total updated (atom 4 i body) (num 0)
  have same := Key.absentChange (RawTree.wfAllIntro i wf)
    (RawTree.absentAllBound i body) next.1 root updatedGraph
  have still : Key.Graph (num 0) updated (atom 4 i body) chosen :=
    same.symm ▸ updatedGraph
  let bound := S (add (atom 4 i body) (add body updated))
  refine ⟨bound,?_⟩
  intro cut table large good _
  have headSmall : lt (atom 4 i body) cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right (atom 4 i body) (add body updated))
        (lt_succ_self _)) large
  have bodySmall : lt body cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt
        (le_trans (le_add_right body updated)
          (le_add_left (atom 4 i body) (add body updated))) (lt_succ_self _)) large
  have envSmall : lt updated cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt
        (le_trans (le_add_left body updated)
          (le_add_left (atom 4 i body) (add body updated))) (lt_succ_self _)) large
  exact good.own (atom 4 i body) body updated headSmall bodySmall envSmall
    (.inr (.inr ⟨i,body,rfl,rfl,wf⟩)) updatedTyped still

/-- Nonemptiness is supplied by the original pinned own rows.
The newly selected degree can be smaller than the fixed priority q. -/
theorem selectMinimum
    (stable : ExtendibleTables.Extendible FamilyHere l base)
    {i body env : M}
    (small : lt (pair (atom 4 i body) env) k)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q)
    (root : Key.Graph (num 0) env (atom 4 i body) chosen)
    (denied : ¬ mark base (atom 4 i body) env) :
    ∃ selected : MinimumHere, le selected.degree q :=
  RelativeResponses.fromResponse
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph positive negative)
    stable small wf typed rank denied (selectedResponds wf typed root)

/-- The projected right child is inside the original point window.
Its response is obtained on this very continuation, making it an
eligible smaller degree in the original cross-history minimum. -/
theorem Minimum.distribution (selected : MinimumHere)
    (room : le k l) {cut table j a b env : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table)
    (stable : ExtendibleTables.Extendible FamilyHere cut table)
    (wa : WF a) (wb : WF b) (absent : Absent j a)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair (atom 3 a (atom 4 j b)) env) cut)
    (alias : Key.Graph (num 0) env (atom 4 j (atom 3 a b)) selected.key) :
    mark table (atom 3 a (atom 4 j b)) env := by
  have binders := Patch.sameBinder selected.graph alias
  subst j
  apply (prefixImplication stable typed small).mpr
  intro condition
  apply Classical.byContradiction
  intro denied
  obtain ⟨left,right,targetKey,shape,rootTarget,aliasTarget⟩ :=
    Conditional.rightHead selected.graph alias
  have children : WF left ∧ WF right :=
    DistFresh.wfImpChildren (shape ▸ selected.formed)
  have rightBelow : lt right selected.body := by
    rw [shape]
    exact Choice.rightSmall 3 left right
  have targetSmall : lt (pair (atom 4 selected.binder right) selected.env) k :=
    MultiArchiveMax.pointSmall (.inl (Conditional.headSmall selected.binder rightBelow))
      selected.small

  have conditionSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.leftSmall 3 a (atom 4 selected.binder b))) small
  have aliasSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.rightSmall 3 a (atom 4 selected.binder b))) small
  have sourceGraph : Key.Graph (num 0) selected.env
      (atom 4 selected.binder (atom 3 left right)) selected.key :=
    shape ▸ selected.graph
  have moved := RelativeResponses.Responds.after selected.response above history
  have originalResponse : RelativeResponses.Responds FamilyHere h cut table
      selected.binder (atom 3 left right) selected.env := shape ▸ moved
  have displayed := Responds.alias originalResponse
    (RawTree.wfImpIntro children.1 children.2) (RawTree.wfImpIntro wa wb)
    selected.typed typed sourceGraph alias
  have dropped := Responds.drop displayed wa absent typed conditionSmall condition
  have targetResponse := Responds.alias dropped wb children.2
    typed selected.typed aliasTarget rootTarget
  obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 selected.binder right)
  have parentRank : Degree
      (atom 4 selected.binder (atom 3 left right)) selected.degree :=
    shape ▸ selected.rank
  have lower := DistRank.targetBelow parentRank rank

  have before : mark base (atom 4 selected.binder right) selected.env :=
    RelativeResponses.Minimum.lowerTrue selected above history stable targetSmall
      children.2 selected.typed rank lower targetResponse
  have rootHistory : ExtendibleTables.Prefix l base table :=
    selected.matching.trans (history.restrict selected.above)
  have targetAtBase := lt_of_lt_of_le targetSmall room
  have current : mark table (atom 4 selected.binder right) selected.env :=
    (rootHistory _ targetAtBase).mp before
  exact denied ((prefixCoherent stable
    (RawTree.wfAllIntro selected.binder children.2)
    (RawTree.wfAllIntro selected.binder wb) selected.typed typed
    (lt_of_lt_of_le targetAtBase (le_trans selected.above above))
    aliasSmall rootTarget aliasTarget).mp current)

theorem Minimum.clause (selected : MinimumHere)
    (room : le k l) {cut table head tail env : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table)
    (stable : ExtendibleTables.Extendible FamilyHere cut table)
    (law : FiniteCut.Clause head tail)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair tail env) cut)
    (alias : Key.Graph (num 0) env head selected.key) :
    mark table tail env := by
  have response := RelativeResponses.Responds.after selected.response above history
  rcases law with ⟨j,y,a,headEqual,wf,safe,sub⟩ |
    ⟨j,a,b,headEqual,tailEqual,wa,wb,absent⟩ |
    ⟨j,a,headEqual,tailEqual,wf⟩
  · subst head
    exact Responds.instanceAt response stable selected.formed selected.typed
      selected.graph wf safe sub typed alias small
  · subst head tail
    exact Minimum.distribution selected room above history stable
      wa wb absent typed small alias
  · subst head tail
    exact Responds.selfAt response stable selected.formed selected.typed
      selected.graph wf typed alias small

theorem Minimum.ownReady (selected : MinimumHere)
    (room : le k l) {cut table requested : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table)
    (stable : ExtendibleTables.Extendible FamilyHere cut table)
    (box : le (pair requested requested) cut) :
    OwnResponses.OwnReady h requested selected.key table := by
  intro head tail env hh ht he law typed alias
  exact Minimum.clause selected room above history stable law typed
    (lt_of_lt_of_le (pair_lt_pair ht he) box) alias

theorem Minimum.deniedOnContinuation (selected : MinimumHere)
    (room : le k l) {cut table : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table) :
    ¬ mark table (atom 4 selected.binder selected.body) selected.env := by
  intro yes
  have rootHistory : ExtendibleTables.Prefix l base table :=
    selected.matching.trans (history.restrict selected.above)
  exact selected.denied
    ((rootHistory _ (lt_of_lt_of_le selected.small room)).mpr yes)

/-- One real continuation simultaneously has every requested own
tail for the new minimum, and bounded negative-source safety for it.
The original pinned coefficients and all their fields survive. -/
theorem Minimum.answer (selected : MinimumHere)
    (room : le k l) (within : le selected.degree r) (requested : M) :
    ∃ cut table, le requested cut ∧ le selected.historyCut cut ∧
      FamilyHere cut table ∧
      ExtendibleTables.Prefix selected.historyCut selected.history table ∧
      ExtendibleTables.Extendible FamilyHere cut table ∧
      OwnResponses.OwnReady h requested selected.key table ∧
      ∀ actual p s u v, le cut actual → Mask h actual p s →
        RankSlice.Slice p r u → RankSlice.Slice s r v →
        GlobalFiniteTable h u v actual table →
        ResponsePrefixes.NoNegativeBelow h requested s selected.key := by
  let target := add requested (pair requested requested)
  obtain ⟨cut,table,after,above,good,history,continued,safe⟩ :=
    Responds.safeContinuation selected.response selected.stable
      selected.formed selected.typed selected.rank within selected.graph requested target
  have requestRoom : le requested cut :=
    le_trans (le_add_right requested (pair requested requested)) after
  have box : le (pair requested requested) cut :=
    le_trans (le_add_left requested (pair requested requested)) after
  exact ⟨cut,table,requestRoom,above,good,history,continued,
    Minimum.ownReady selected room above history continued box,safe⟩

#print axioms selectedResponds
#print axioms selectMinimum
#print axioms Minimum.distribution
#print axioms Minimum.clause
#print axioms Minimum.answer
end LTF.RULES.RankTail.FiniteRefutation.Pinned
