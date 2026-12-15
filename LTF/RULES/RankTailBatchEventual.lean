import LTF.RULES.RankTailPinnedGapBatch
import LTF.RULES.RankTailImageFamily
import LTF.RULES.ExtendibleProperties

/-! Eventual versions of the actual batch response. A fixed query
prefix of every sufficiently late table is extendible, so the own
clauses are available for all late representations, not only for a
separately selected stable response. -/
namespace LTF.RULES.ExtendibleTables
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}

/-- Only finitely many prefixes occur at a fixed internal cutoff.
All prefixes which fail to extend are absent beyond one common
cutoff. This uses no inhabitedness assumption on the family. -/
theorem eventuallyStable (definedF : Definable₂ F) (closed : Closed F)
    (queryCut : M) :
    ∃ bound, ∀ cut table, le bound cut → F cut table →
      Extendible F queryCut table := by
  have badDefined : Definable (fun table : M => ¬ Extendible F queryCut table) := by
    unfold Definable
    exact dp_not (app₂ (defined definedF) (dt_const queryCut) (dt_var 0))
  have same : ∀ table other, Prefix queryCut table other →
      ((¬ Extendible F queryCut table) ↔ (¬ Extendible F queryCut other)) := by
    intro table other matching
    exact not_congr ⟨fun stable => stable.change matching,
      fun stable => stable.change matching.symm⟩
  obtain ⟨bound,absent⟩ := eventuallyExcluded definedF closed badDefined same
    (fun _ _ stable missing => missing stable)
  exact ⟨bound,fun cut table above good =>
    Classical.byContradiction (absent cut above table good)⟩

#print axioms eventuallyStable
end LTF.RULES.ExtendibleTables

namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open Choice (Next)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open RelativeResponses.Pattern (Saturated Batch)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph a d level batch : M}

local notation "FamilyHere" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

local notation "StateHere" => Saturated FamilyHere h k l base

local notation "MinimumHere" =>
  Minimum h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

/-- One fixed window of own clauses holds in every sufficiently late
actual family member carrying the selected history. -/
theorem batchOwnEventually
    (selected : MinimumHere) (same : selected.degree = q)
    (state : StateHere) (records : Batch state.code base q batch)
    (room : le k l) (pointBox : M) :
    ∃ bound, ∀ cut table, le bound cut → FamilyHere cut table →
      ExtendibleTables.Prefix state.cut state.table table →
      ∀ key, bit batch key → OwnResponses.OwnReady h pointBox key table := by
  let queryCut := add state.cut (pair pointBox pointBox)
  obtain ⟨bound,stableAt⟩ := ExtendibleTables.eventuallyStable
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d)
    (familyClosed h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) queryCut
  refine ⟨bound,?_⟩
  intro cut table above good history key added head tail env hh ht he law typed origin
  exact batchClause selected same state records room added
    (le_add_right state.cut (pair pointBox pointBox)) history
    (stableAt cut table above good) law typed
    (lt_of_lt_of_le (pair_lt_pair ht he)
      (le_add_left state.cut (pair pointBox pointBox))) origin

/-- The three thresholds concern the same fixed body window:
own clauses, negative safety, and absence of intermediate positive
sources. They are all collected before the actual family member. -/
theorem batchBodyEventually
    (selected : MinimumHere) (same : selected.degree = q)
    (state : StateHere) (records : Batch state.code base q batch)
    (room : le k l) (within : le q r)
    (least : ∀ degree, lt degree level →
      ¬ PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d degree)
    (inside : le level r)
    {parentBinder body parentEnv value updated : M}
    (marked : mark seedP (atom 4 parentBinder body) parentEnv)
    (parentRank : Degree (atom 4 parentBinder body) level)
    (typed : Assignment.Admissible (names h) parentEnv)
    (domain : names h value) (next : Next parentEnv parentBinder value updated) :
    ∃ pointBox bound, lt (pair body updated) pointBox ∧
      ∀ cut table code, le bound cut → FamilyHere cut table →
        ExtendibleTables.Prefix state.cut state.table table →
        (∀ c e, WF c → Assignment.Admissible (names h) e →
          lt (pair c e) pointBox →
            (Truncate.Read (Coded.Terminal code) c e ↔ mark table c e)) →
        Truncate.Read (PlainBatch.Terminal (Coded.Terminal code) q batch)
          body updated := by
  let pointBox := S (pair body updated)
  obtain ⟨ownBound,ownLater⟩ :=
    batchOwnEventually selected same state records room pointBox
  obtain ⟨safeBound,safeLater⟩ := batchSafeBound state records within pointBox
  obtain ⟨gapBound,gapLater⟩ := eventualGap least pointBox
  let rest := add pointBox (add ownBound (add safeBound gapBound))
  let bound := S (add value rest)
  refine ⟨pointBox,bound,lt_succ_self _,?_⟩
  intro cut table code above good history matching
  have whole : le (add value rest) cut :=
    le_trans (le_of_lt (lt_succ_self _)) above
  have valueSmall : lt value cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right value rest) (lt_succ_self _)) above
  have restRoom : le rest cut := le_trans (le_add_left value rest) whole
  have pointRoom : le pointBox cut :=
    le_trans (le_add_right pointBox (add ownBound (add safeBound gapBound))) restRoom
  have ownTail : le (add ownBound (add safeBound gapBound)) cut :=
    le_trans (le_add_left pointBox (add ownBound (add safeBound gapBound))) restRoom
  have ownRoom : le ownBound cut :=
    le_trans (le_add_right ownBound (add safeBound gapBound)) ownTail
  have safeTail : le (add safeBound gapBound) cut :=
    le_trans (le_add_left ownBound (add safeBound gapBound)) ownTail
  have safeRoom : le safeBound cut := le_trans (le_add_right safeBound gapBound) safeTail
  have gapRoom : le gapBound cut := le_trans (le_add_left safeBound gapBound) safeTail
  apply good.positiveBatchBody (Batch.atRank state records) marked parentRank inside
    typed domain next valueSmall (lt_succ_self _) pointRoom matching
    (ownLater cut table ownRoom good history)
  · intro actual p s u v actualRoom source left right joint key added
    exact safeLater cut safeRoom key added table actual p s u v actualRoom
      good source left right joint history
  · exact gapLater cut gapRoom

/-- This is a genuine response in the image family. Its source family
carries the unchanged selected old history. Every late image has the
required true body; the conclusion is not inferred from a single
existentially chosen repaired table. -/
theorem batchImageResponds
    (selected : MinimumHere) (same : selected.degree = q)
    (state : StateHere) (records : Batch state.code base q batch)
    (room : le k l) (within : le q r)
    (least : ∀ degree, lt degree level →
      ¬ PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d degree)
    (inside : le level r)
    {parentBinder body parentEnv : M}
    (marked : mark seedP (atom 4 parentBinder body) parentEnv)
    (parentRank : Degree (atom 4 parentBinder body) level)
    (typed : Assignment.Admissible (names h) parentEnv)
    (imageCut imageOld : M) :
    RelativeResponses.Responds
      (EvaluationImage.Family h
        (fun cut table => FamilyHere cut table ∧
          ExtendibleTables.Prefix state.cut state.table table)
        (fun code c e =>
          Truncate.Read (PlainBatch.Terminal (Coded.Terminal code) q batch) c e))
      h imageCut imageOld parentBinder body parentEnv := by
  obtain ⟨witness,good,_⟩ := state.stable state.cut (le_refl state.cut)
  obtain ⟨actual,p,s,u,v,_,_,_,_,_,source,keep,_⟩ := good
  have formed : WF body :=
    NormImages.wfAll (source.formed (.inl (keep.1 _ _ marked)))
  intro value updated domain next
  obtain ⟨pointBox,bound,query,positive⟩ :=
    batchBodyEventually selected same state records room within least inside
      marked parentRank typed domain next
  refine ⟨add bound pointBox,?_⟩
  intro cut table above image history
  obtain ⟨original,code,⟨good,oldHistory⟩,before,after⟩ := image
  have late : le bound cut := le_trans (le_add_right bound pointBox) above
  have boxRoom : le pointBox cut := le_trans (le_add_left bound pointBox) above
  have trueBody := positive cut original code late good oldHistory
    (fun c e wf admitted small =>
      before c e wf admitted (lt_of_lt_of_le small boxRoom))
  exact (after body updated formed (Assignment.preserves typed domain next.1)
    (lt_of_lt_of_le query boxRoom)).mp trueBody

#print axioms batchOwnEventually
#print axioms batchBodyEventually
#print axioms batchImageResponds
end LTF.RULES.RankTail.FiniteRefutation.Pinned
