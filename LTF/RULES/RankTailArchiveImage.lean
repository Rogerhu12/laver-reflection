import LTF.RULES.RankTailBatchArchive
import LTF.RULES.RankTailBatchImage

/-! High-degree archives preserve the complete saturated response
code at lower visible degrees. Counterexamples are lifted through
actual old continuations while the whole image history is retained. -/
namespace LTF.RULES.RankTail.RelativeResponses.Pattern
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS nodes anchor initial q batch archive key : M}

def ArchiveEval (q batch archive z c e : M) :=
  Truncate.Read (BatchArchive.Terminal (Coded.Terminal z) q batch archive) c e

def ArchiveImage (h : M) (F : M → M → Prop)
    (historyCut current q batch archive cut table : M) :=
  EvaluationImage.Family h (HistoryFamily F historyCut current)
    (ArchiveEval q batch archive) cut table

theorem archiveEvalDefined (q batch archive : M) :
    Definable₃ (ArchiveEval (M := M) q batch archive) :=
  BatchArchive.readUniform q batch archive

theorem archiveImageDefined (defined : Definable₂ F)
    (h historyCut current q batch archive : M) :
    Definable₂ (ArchiveImage h F historyCut current q batch archive) :=
  EvaluationImage.familyDefined h (historyDefined defined historyCut current)
    (archiveEvalDefined q batch archive)

theorem archiveImageClosed {historyCut current : M}
    (closed : ExtendibleTables.Closed F) :
    ExtendibleTables.Closed (ArchiveImage h F historyCut current q batch archive) :=
  EvaluationImage.familyClosed (h := h)
    (F := HistoryFamily F historyCut current) (Eval := ArchiveEval q batch archive)
    (historyClosed (F := F) (historyCut := historyCut) (current := current) closed)

theorem Saturated.archiveComplete
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table) (cut : M) :
    ∃ table, ArchiveImage h F state.cut state.table q batch archive cut table ∧
      ExtendibleTables.Extendible
        (ArchiveImage h F state.cut state.table q batch archive) cut table :=
  EvaluationImage.complete
    (historyDefined defined state.cut state.table)
    (archiveEvalDefined q batch archive)
    (historyClosed (F := F) (historyCut := state.cut) (current := state.table) closed)
    (fun cut table good => actual cut table good.1)
    (state.historyEvery closed) cut

theorem archiveBody {i body env degree z : M}
    (above : BatchArchive.Above q archive)
    (ranked : BatchPatch.AtRank q batch)
    (wf : WF body) (rank : Degree (atom 4 i body) degree)
    (within : le degree q) :
    ArchiveEval q batch archive z body env ↔
      Truncate.Read (Coded.Terminal z) body env :=
  (BatchArchive.lowRead (Coded.terminalDefined z) above
    (RankBoolean.mono (bodyHull wf rank)
      (le_trans within (le_of_lt (lt_succ_self q))))).trans
    (PlainBatch.lowerRead (Coded.terminalDefined z) ranked
      (RankBoolean.mono (bodyHull wf rank) within))

theorem Saturated.responseArchive
    (state : Saturated F h nodes anchor initial)
    (above : BatchArchive.Above q archive)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree q)
    (response : Responds F h state.cut state.table i body env) :
    Responds (ArchiveImage h F state.cut state.table q batch archive)
      h imageCut imageOld i body env := by
  intro value updated domain step
  obtain ⟨bound,ready⟩ := response value updated domain step
  let point := pair body updated
  refine ⟨add bound (S point),?_⟩
  intro cut table large image _
  obtain ⟨original,z,source,before,after⟩ := image
  have threshold : le bound cut :=
    le_trans (le_add_right bound (S point)) large
  have small : lt point cut :=
    lt_of_lt_of_le (lt_succ_self point)
      (le_trans (le_add_left bound (S point)) large)
  have admitted := Assignment.preserves typed domain step.1
  have oldBody : Truncate.Read (Coded.Terminal z) body updated :=
    (before body updated wf admitted small).mpr
      (ready cut original threshold source.1 source.2)
  exact (after body updated wf admitted small).mp
    ((archiveBody above ranked wf rank within).mpr oldBody)

/-- This uses a real counter continuation of the original family.
The fixed archive is evaluated on its actual new code and retains
all old image bits, including those with no semantic interpretation. -/
theorem Saturated.archiveOmitted
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (aboveArchive : BatchArchive.Above q archive)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (ArchiveImage h F state.cut state.table q batch archive) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree q)
    (missing : ¬ mark state.code (atom 4 i body) env) :
    ¬ Responds (ArchiveImage h F state.cut state.table q batch archive)
      h imageCut imageOld i body env := by
  obtain ⟨oldCut,oldInput,oldCode,stateRoom,imageRoom,source,oldStable,
      oldRead,imageRead⟩ :=
    EvaluationImage.lift
      (historyDefined defined state.cut state.table)
      (archiveEvalDefined q batch archive)
      (historyClosed (F := F) (historyCut := state.cut) (current := state.table) closed) stable state.cut
  have originalStable : ExtendibleTables.Extendible F oldCut oldInput :=
    oldStable.map (fun _ _ good => good.1)
  obtain ⟨value,updated,domain,step,frequent⟩ :=
    state.counterAt defined closed stateRoom source.2 originalStable
      small wf typed missing
  have updatedTyped := Assignment.preserves typed domain step.1
  intro claimed
  obtain ⟨bound,ready⟩ := claimed value updated domain step
  obtain ⟨cut,input,high,oldRoom,query,good,history,denied,_⟩ := frequent bound
  have original := actual cut input good
  obtain ⟨p,s,u,v,mask,keep,left,right,joint⟩ := original.1
  obtain ⟨keyBound,keys⟩ := Key.pointBound cut
  obtain ⟨newCode,_,_,newRead⟩ :=
    Coded.encodeAtBound keys joint original.2.tableAtoms
  have encoded : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Coded.Terminal z) c e) newCode cut input :=
    newRead
  have imageRoomNow : le imageCut cut := le_trans imageRoom oldRoom
  have preserved : EvaluationImage.Exact h (ArchiveEval q batch archive)
      newCode imageCut imageOld :=
    BatchArchive.transportExact (history.restrict imageRoom)
      (oldRead.restrict imageRoom) (encoded.restrict imageRoomNow) imageRead
  obtain ⟨output,_,outputRead,outputHistory⟩ :=
    EvaluationImage.encodeAfter (archiveEvalDefined q batch archive) imageRoomNow preserved
  have held : HistoryFamily F state.cut state.table cut input :=
    ⟨good,source.2.trans (history.restrict stateRoom)⟩
  have member : ArchiveImage h F state.cut state.table q batch archive cut output :=
    ⟨input,newCode,held,encoded,outputRead⟩
  have imageBody := ready cut output high member outputHistory
  have archivedBody : ArchiveEval q batch archive newCode body updated :=
    (outputRead body updated wf updatedTyped query).mpr imageBody
  have originalBody : Truncate.Read (Coded.Terminal newCode) body updated :=
    (archiveBody aboveArchive ranked wf rank within).mp archivedBody
  exact denied ((encoded body updated wf updatedTyped query).mp originalBody)

theorem Saturated.archiveCounterAt
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (aboveArchive : BatchArchive.Above q archive)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (ArchiveImage h F state.cut state.table q batch archive) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree q)
    (missing : ¬ mark state.code (atom 4 i body) env) :
    ∃ value updated, names h value ∧ Choice.Next env i value updated ∧
      ∀ requested, ∃ cut table, le requested cut ∧ le imageCut cut ∧
        lt (pair body updated) cut ∧
        ArchiveImage h F state.cut state.table q batch archive cut table ∧
        ExtendibleTables.Prefix imageCut imageOld table ∧
        ¬ mark table body updated ∧
        ExtendibleTables.Extendible
          (ArchiveImage h F state.cut state.table q batch archive) cut table :=
  RelativeResponses.notResponds
    (archiveImageDefined defined h state.cut state.table q batch archive)
    (archiveImageClosed (h := h) (F := F) (historyCut := state.cut)
      (current := state.table) (q := q) (batch := batch) (archive := archive) closed)
    (state.archiveOmitted defined closed actual aboveArchive ranked stable
      small wf typed rank within missing)

/-- The full original response code remains exact throughout every
fixed high archive and every extendible history of its image family. -/
theorem Saturated.archiveResponseIff
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (aboveArchive : BatchArchive.Above q archive)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (ArchiveImage h F state.cut state.table q batch archive) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree q) :
    Responds (ArchiveImage h F state.cut state.table q batch archive)
        h imageCut imageOld i body env ↔
      mark state.code (atom 4 i body) env := by
  constructor
  · intro response
    apply Classical.byContradiction
    intro missing
    exact state.archiveOmitted defined closed actual aboveArchive ranked stable
      small wf typed rank within missing response
  · intro present
    have response := (((state.records _).mp present).2.unpack).2.2
    exact state.responseArchive aboveArchive ranked wf typed rank within response

theorem Batch.archiveMember
    (state : Saturated F h nodes anchor initial)
    (records : Batch state.code initial q batch)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (aboveArchive : BatchArchive.Above q archive)
    {i body env imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (ArchiveImage h F state.cut state.table q batch archive) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q)
    (denied : ¬ mark initial (atom 4 i body) env)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (response : Responds (ArchiveImage h F state.cut state.table q batch archive)
      h imageCut imageOld i body env) : bit batch key := by
  have present := (state.archiveResponseIff defined closed actual aboveArchive
    (Batch.atRank state records) stable small wf typed rank (le_refl q)).mp response
  exact (records key).mpr ⟨i,body,env,present,rank,denied,origin⟩

theorem archiveNoLower
    (minimum : RelativeResponses.Minimum F h nodes anchor initial)
    (same : minimum.degree = q)
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (aboveArchive : BatchArchive.Above q archive)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (ArchiveImage h F state.cut state.table q batch archive) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (lower : lt degree q)
    (denied : ¬ mark initial (atom 4 i body) env) :
    ¬ Responds (ArchiveImage h F state.cut state.table q batch archive)
      h imageCut imageOld i body env := by
  intro response
  have present := (state.archiveResponseIff defined closed actual aboveArchive ranked
    stable small wf typed rank (le_of_lt lower)).mp response
  have oldResponse := (((state.records _).mp present).2.unpack).2.2
  exact minimum.noLowerAt state.above state.history state.stable
    small wf typed rank denied oldResponse (same.symm ▸ lower)

#print axioms Saturated.archiveComplete
#print axioms Saturated.responseArchive
#print axioms Saturated.archiveCounterAt
#print axioms Saturated.archiveResponseIff
#print axioms Batch.archiveMember
#print axioms archiveNoLower
end LTF.RULES.RankTail.RelativeResponses.Pattern
