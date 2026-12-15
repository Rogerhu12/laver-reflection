import LTF.RULES.RankTailResponseBatch
import LTF.RULES.RankTailImageReading
import LTF.RULES.RankTailPlainBatch

/-! Response stability is transported through actual finite images.
The input family keeps the saturated old history literally. Image
responses and old responses are different predicates. -/
namespace LTF.RULES.RankTail.RelativeResponses.Pattern
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS nodes anchor initial q batch key historyCut current : M}

def HistoryFamily (F : M → M → Prop) (historyCut current cut table : M) :=
  F cut table ∧ ExtendibleTables.Prefix historyCut current table

theorem historyDefined (defined : Definable₂ F) (historyCut current : M) :
    Definable₂ (HistoryFamily F historyCut current) := by
  unfold Definable₂ HistoryFamily
  exact dp_and (app₂ defined (dt_var 0) (dt_var 1))
    (app₂ (ExtendibleTables.prefixDefined historyCut)
      (dt_const current) (dt_var 1))

theorem historyClosed (closed : ExtendibleTables.Closed F) :
    ExtendibleTables.Closed (HistoryFamily F historyCut current) :=
  fun smaller good => ⟨closed smaller good.1,good.2⟩

theorem Saturated.historyStable (state : Saturated F h nodes anchor initial) :
    ExtendibleTables.Extendible
      (HistoryFamily F state.cut state.table) state.cut state.table := by
  intro cut above
  obtain ⟨table,good,history⟩ := state.stable cut above
  exact ⟨table,⟨good,history⟩,history⟩

theorem Saturated.historyEvery (state : Saturated F h nodes anchor initial)
    (closed : ExtendibleTables.Closed F) (cut : M) :
    ∃ table, HistoryFamily F state.cut state.table cut table := by
  obtain ⟨table,good,history⟩ :=
    state.stable (add state.cut cut) (le_add_right state.cut cut)
  exact ⟨table,closed (le_add_left state.cut cut) good,history⟩

theorem bodyHull {i body : M} (wf : WF body) (rank : Degree (atom 4 i body) q) :
    RankBoolean.Hull q body := by
  obtain ⟨degree,actual⟩ := KeyDegree.total body
  exact RankBoolean.base ⟨wf,degree,actual,KeyDegree.forallBody wf rank actual⟩

def PlainEval (q batch z c e : M) :=
  Truncate.Read (PlainBatch.Terminal (Coded.Terminal z) q batch) c e

def Image (h : M) (F : M → M → Prop)
    (historyCut current q batch cut table : M) :=
  EvaluationImage.Family h (HistoryFamily F historyCut current)
    (PlainEval q batch) cut table

theorem plainDefined (q batch : M) : Definable₃ (PlainEval (M := M) q batch) :=
  EvaluationImage.plainReadUniform q batch

theorem imageDefined (defined : Definable₂ F) (h historyCut current q batch : M) :
    Definable₂ (Image h F historyCut current q batch) :=
  EvaluationImage.familyDefined h (historyDefined defined historyCut current)
    (plainDefined q batch)

theorem imageClosed (closed : ExtendibleTables.Closed F) :
    ExtendibleTables.Closed (Image h F historyCut current q batch) :=
  EvaluationImage.familyClosed (h := h)
    (F := HistoryFamily F historyCut current) (Eval := PlainEval q batch)
    (historyClosed (F := F) (historyCut := historyCut) (current := current) closed)

theorem Saturated.imageComplete
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table) (cut : M) :
    ∃ table, Image h F state.cut state.table q batch cut table ∧
      ExtendibleTables.Extendible
        (Image h F state.cut state.table q batch) cut table :=
  EvaluationImage.complete
    (historyDefined defined state.cut state.table) (plainDefined q batch)
    (historyClosed (F := F) (historyCut := state.cut) (current := state.table) closed)
    (fun cut table good => actual cut table good.1)
    (state.historyEvery closed) cut

/-- Positive responses are translated by reading the same actual
body at its strictly lower degree. This does not identify the old
and transformed response predicates. -/
theorem Batch.imageResponds (state : Saturated F h nodes anchor initial)
    (records : Batch state.code initial q batch)
    {i body env imageCut imageOld : M}
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q)
    (targetGraph : Key.Graph (num 0) env (atom 4 i body) key)
    (added : bit batch key) :
    Responds (Image h F state.cut state.table q batch)
      h imageCut imageOld i body env := by
  obtain ⟨sourceBinder,sourceBody,sourceEnv,_,sourceWF,sourceTyped,
      _,_,sourceGraph,response⟩ := Batch.responses state records added
  have binders : sourceBinder = i := Patch.sameBinder sourceGraph targetGraph
  subst sourceBinder
  intro value updated domain step
  obtain ⟨sourceUpdate,sourceNext⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨bodyKey,leftGraph,rightGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads sourceWF sourceGraph targetGraph sourceNext step
  obtain ⟨bound,ready⟩ := response value sourceUpdate domain sourceNext
  let points := S (add (pair sourceBody sourceUpdate) (pair body updated))
  refine ⟨add bound points,?_⟩
  intro cut table large image _
  obtain ⟨original,z,source,before,after⟩ := image
  have threshold : le bound cut := le_trans (le_add_right bound points) large
  have room : le points cut := le_trans (le_add_left bound points) large
  have sourceSmall : lt (pair sourceBody sourceUpdate) cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right (pair sourceBody sourceUpdate) (pair body updated))
        (lt_succ_self _)) room
  have targetSmall : lt (pair body updated) cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_left (pair sourceBody sourceUpdate) (pair body updated))
        (lt_succ_self _)) room
  have sourceAdmitted := Assignment.preserves sourceTyped domain sourceNext.1
  have targetAdmitted := Assignment.preserves typed domain step.1
  have oldSource : Truncate.Read (Coded.Terminal z) sourceBody sourceUpdate :=
    (before sourceBody sourceUpdate sourceWF sourceAdmitted sourceSmall).mpr
      (ready cut original threshold source.1 source.2)
  have oldTarget : Truncate.Read (Coded.Terminal z) body updated :=
    (Truncate.readAt rightGraph).mpr ((Truncate.readAt leftGraph).mp oldSource)
  exact (after body updated wf targetAdmitted targetSmall).mp
    ((PlainBatch.lowerRead (Coded.terminalDefined z)
      (Batch.atRank state records) (bodyHull wf rank)).mpr oldTarget)

/-- Every old response with universal degree at most the patch
degree translates to the image family. Only its body is compared. -/
theorem Saturated.responseImage
    (state : Saturated F h nodes anchor initial)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree q)
    (response : Responds F h state.cut state.table i body env) :
    Responds (Image h F state.cut state.table q batch)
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
    ((PlainBatch.lowerRead (Coded.terminalDefined z)
      ranked (RankBoolean.mono (bodyHull wf rank) within)).mpr oldBody)

/-- Lift the entire image history to one genuinely extendible old
history. A permanently omitted old response then has a concrete old
counter. Prefix locality transports its image history, and the strict
body degree transports its false bit. -/
theorem Saturated.imageOmitted
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (Image h F state.cut state.table q batch) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree q)
    (missing : ¬ mark state.code (atom 4 i body) env) :
    ¬ Responds (Image h F state.cut state.table q batch)
      h imageCut imageOld i body env := by
  obtain ⟨oldCut,oldInput,oldCode,stateRoom,imageRoom,source,oldStable,
      oldRead,imageRead⟩ :=
    EvaluationImage.lift
      (historyDefined defined state.cut state.table) (plainDefined q batch)
      (historyClosed (F := F) (historyCut := state.cut) (current := state.table) closed) stable state.cut
  have originalStable : ExtendibleTables.Extendible F oldCut oldInput :=
    oldStable.map (fun _ _ good => good.1)
  obtain ⟨value,updated,domain,step,frequent⟩ :=
    state.counterAt defined closed stateRoom source.2 originalStable
      small wf typed missing
  have updatedTyped := Assignment.preserves typed domain step.1
  intro claimed
  obtain ⟨bound,ready⟩ := claimed value updated domain step
  obtain ⟨cut,input,high,above,query,good,history,denied,_⟩ := frequent bound
  have original := actual cut input good
  obtain ⟨p,s,u,v,mask,keep,left,right,joint⟩ := original.1
  obtain ⟨keyBound,keys⟩ := Key.pointBound cut
  obtain ⟨newCode,_,_,newRead⟩ :=
    Coded.encodeAtBound keys joint original.2.tableAtoms
  have encoded : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Coded.Terminal z) c e) newCode cut input :=
    newRead
  have imageRoomNow : le imageCut cut := le_trans imageRoom above
  have preserved : EvaluationImage.Exact h (PlainEval q batch)
      newCode imageCut imageOld :=
    EvaluationImage.plainTransport q batch (history.restrict imageRoom)
      (oldRead.restrict imageRoom) (encoded.restrict imageRoomNow) imageRead
  obtain ⟨output,_,outputRead,outputHistory⟩ :=
    EvaluationImage.encodeAfter (plainDefined q batch) imageRoomNow preserved
  have held : HistoryFamily F state.cut state.table cut input :=
    ⟨good,source.2.trans (history.restrict stateRoom)⟩
  have member : Image h F state.cut state.table q batch cut output :=
    ⟨input,newCode,held,encoded,outputRead⟩
  have imageBody := ready cut output high member outputHistory
  have patchedBody : PlainEval q batch newCode body updated :=
    (outputRead body updated wf updatedTyped query).mpr imageBody
  have originalBody : Truncate.Read (Coded.Terminal newCode) body updated :=
    (PlainBatch.lowerRead (Coded.terminalDefined newCode) ranked
      (RankBoolean.mono (bodyHull wf rank) within)).mp patchedBody
  exact denied ((encoded body updated wf updatedTyped query).mp originalBody)

/-- The failure above supplies actual stable image counter prefixes,
with one fixed value and actual least update. The image family is
never silently replaced by the original family. -/
theorem Saturated.imageCounterAt
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (Image h F state.cut state.table q batch) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree q)
    (missing : ¬ mark state.code (atom 4 i body) env) :
    ∃ value updated, names h value ∧ Choice.Next env i value updated ∧
      ∀ requested, ∃ cut table, le requested cut ∧ le imageCut cut ∧
        lt (pair body updated) cut ∧
        Image h F state.cut state.table q batch cut table ∧
        ExtendibleTables.Prefix imageCut imageOld table ∧
        ¬ mark table body updated ∧
        ExtendibleTables.Extendible
          (Image h F state.cut state.table q batch) cut table :=
  RelativeResponses.notResponds
    (imageDefined defined h state.cut state.table q batch) (imageClosed (h := h) (F := F) (historyCut := state.cut)
      (current := state.table) (q := q) (batch := batch) closed)
    (state.imageOmitted defined closed actual ranked stable small wf typed rank within missing)

theorem Batch.imageCounterAt
    (state : Saturated F h nodes anchor initial)
    (records : Batch state.code initial q batch)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    {i body env imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (Image h F state.cut state.table q batch) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q)
    (denied : ¬ mark initial (atom 4 i body) env)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (missing : ¬ bit batch key) :
    ∃ value updated, names h value ∧ Choice.Next env i value updated ∧
      ∀ requested, ∃ cut table, le requested cut ∧ le imageCut cut ∧
        lt (pair body updated) cut ∧
        Image h F state.cut state.table q batch cut table ∧
        ExtendibleTables.Prefix imageCut imageOld table ∧
        ¬ mark table body updated ∧
        ExtendibleTables.Extendible
          (Image h F state.cut state.table q batch) cut table := by
  have absent : ¬ mark state.code (atom 4 i body) env :=
    fun hit => missing ((records key).mpr ⟨i,body,env,hit,rank,denied,origin⟩)
  exact state.imageCounterAt defined closed actual (Batch.atRank state records)
    stable small wf typed rank (le_refl q) absent

/-- On every genuinely extendible image history, the old complete
response code is still exact for visible universal degrees at most
the patch degree. The two response predicates remain distinct. -/
theorem Saturated.imageResponseIff
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (Image h F state.cut state.table q batch) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree q) :
    Responds (Image h F state.cut state.table q batch)
        h imageCut imageOld i body env ↔
      mark state.code (atom 4 i body) env := by
  constructor
  · intro response
    apply Classical.byContradiction
    intro missing
    exact state.imageOmitted defined closed actual ranked stable small
      wf typed rank within missing response
  · intro present
    have response := (((state.records _).mp present).2.unpack).2.2
    exact state.responseImage ranked wf typed rank within response

/-- A new responding false target at the batch degree was already
selected. This is a statement about a genuine image history. -/
theorem Batch.imageMember
    (state : Saturated F h nodes anchor initial)
    (records : Batch state.code initial q batch)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    {i body env imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (Image h F state.cut state.table q batch) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q)
    (denied : ¬ mark initial (atom 4 i body) env)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (response : Responds (Image h F state.cut state.table q batch)
      h imageCut imageOld i body env) : bit batch key := by
  have present := (state.imageResponseIff defined closed actual
    (Batch.atRank state records) stable small wf typed rank (le_refl q)).mp response
  exact (records key).mpr ⟨i,body,env,present,rank,denied,origin⟩

/-- A smaller false visible target cannot become responding in the
image family. That would be a real smaller candidate for the old
minimum, on the saturated original history. -/
theorem imageNoLower
    (minimum : RelativeResponses.Minimum F h nodes anchor initial)
    (same : minimum.degree = q)
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (ranked : BatchPatch.AtRank q batch)
    {i body env degree imageCut imageOld : M}
    (stable : ExtendibleTables.Extendible
      (Image h F state.cut state.table q batch) imageCut imageOld)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (lower : lt degree q)
    (denied : ¬ mark initial (atom 4 i body) env) :
    ¬ Responds (Image h F state.cut state.table q batch)
      h imageCut imageOld i body env := by
  intro response
  have present := (state.imageResponseIff defined closed actual ranked
    stable small wf typed rank (le_of_lt lower)).mp response
  have oldResponse := (((state.records _).mp present).2.unpack).2.2
  exact minimum.noLowerAt state.above state.history state.stable
    small wf typed rank denied oldResponse (same.symm ▸ lower)

#print axioms Saturated.responseImage
#print axioms Saturated.imageOmitted
#print axioms Saturated.imageCounterAt
#print axioms Saturated.imageResponseIff
#print axioms Batch.imageCounterAt
#print axioms Batch.imageMember
#print axioms imageNoLower
end LTF.RULES.RankTail.RelativeResponses.Pattern
