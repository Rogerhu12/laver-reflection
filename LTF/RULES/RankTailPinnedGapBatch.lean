import LTF.RULES.RankTailPinnedGapRead
import LTF.RULES.RankTailPinnedBatch
import LTF.RULES.RankTailGapBatch
import LTF.RULES.RankTailTableCode

/-! A single pinned continuation supplies every own consequent of a
same-degree response batch, its simultaneous negative safety, and all
bounded actual parent responses. The table is encoded only after that
one continuation has been chosen. -/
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
  limit graph a d requested tableCode code pointBox level batch : M}

local notation "FamilyHere" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

local notation "StateHere" => Saturated FamilyHere h k l base

local notation "MinimumHere" =>
  Minimum h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

/-- The actual representation used here is the one already belonging
to the supplied family member. All batch keys are safe in that same
representation; no separate response is chosen for an individual key. -/
theorem Family.positiveBatchBody
    (good : FamilyHere requested tableCode)
    (ranked : BatchPatch.AtRank q batch)
    {parentBinder body parentEnv value updated : M}
    (marked : mark seedP (atom 4 parentBinder body) parentEnv)
    (parentRank : Degree (atom 4 parentBinder body) level)
    (inside : le level r)
    (typed : Assignment.Admissible (names h) parentEnv)
    (domain : names h value) (next : Next parentEnv parentBinder value updated)
    (allowed : lt value requested)
    (query : lt (pair body updated) pointBox)
    (boxRoom : le pointBox requested)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) pointBox →
        (Truncate.Read (Coded.Terminal code) c e ↔ mark tableCode c e))
    (ready : ∀ key, bit batch key →
      OwnResponses.OwnReady h pointBox key tableCode)
    (safe : ∀ actual p s u v, le requested actual → Mask h actual p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      GlobalFiniteTable h u v actual tableCode →
      ∀ key, bit batch key → ResponsePrefixes.NoNegativeBelow h pointBox s key)
    (gap : ∀ i body env degree,
      lt (pair (atom 4 i body) env) pointBox → WF body →
      Assignment.Admissible (names h) env → Degree (atom 4 i body) degree →
      lt q degree → lt degree level →
      ¬ Occurs h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d (pair (atom 4 i body) env) requested) :
    Truncate.Read (PlainBatch.Terminal (Coded.Terminal code) q batch)
      body updated := by
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,source,keep,left,right,
    joint,atoms,history,record,positive,negative,ownChosen,safeChosen⟩ := good
  have missing : ∀ i other env degree,
      lt (pair (atom 4 i other) env) pointBox → WF other →
      Assignment.Admissible (names h) env →
      Degree (atom 4 i other) degree → lt q degree → lt degree level →
      ¬ mark p (atom 4 i other) env := by
    intro i other env degree small wf admitted atDegree higher lower hit
    have lowerR : lt degree r := lt_of_lt_of_le lower inside
    have member : RankSlice.Family r (atom 4 i other) :=
      ⟨RawTree.wfAllIntro i wf,degree,atDegree,lowerR⟩
    have inSlice := left.keeps member hit
    exact gap i other env degree small wf admitted atDegree higher lower
      ⟨atom 4 i other,env,tableCode,actual,p,s,u,v,rfl,inSlice,
        large,above,goalRoom,windowRoom,box,source,keep,left,right,joint,atoms,
        history,record,positive,negative,ownChosen,safeChosen⟩
  obtain ⟨localP,localLeft⟩ := RankSlice.clip p level
  obtain ⟨localS,localRight⟩ := RankSlice.clip s level
  exact GapBatch.positive (Coded.terminalDefined code) source left right joint
    localLeft localRight inside ranked (keep.1 _ _ marked) parentRank
    (.inl (lt_of_lt_of_le allowed large)) domain next
    (Assignment.preserves typed domain next.1)
    query (le_trans boxRoom large) matching ready (Coded.atomicAt code updated)
    missing (safe actual p s u v large source left right joint)

/-- The query and value windows are fixed first. One later pinned
response then realizes the whole batch and every seeded parent
response at this degree within those windows. The output includes
the actual finite code for that same atomically correct table. -/
theorem batchParentBodies
    (selected : MinimumHere) (same : selected.degree = q)
    (state : StateHere) (records : Batch state.code base q batch)
    (room : le k l) (within : le q r)
    (least : ∀ degree, lt degree level →
      ¬ PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d degree)
    (inside : le level r) (pointBox valueLimit requested : M) :
    ∃ cut table bound code,
      le requested cut ∧ le pointBox cut ∧ le valueLimit cut ∧
      le state.cut cut ∧ FamilyHere cut table ∧
      ExtendibleTables.Prefix state.cut state.table table ∧
      ExtendibleTables.Extendible FamilyHere cut table ∧
      lt code (pow (num 2) bound) ∧
      (∀ c e, WF c → Assignment.Admissible (names h) e →
        lt (pair c e) cut →
          (Truncate.Read (Coded.Terminal code) c e ↔ mark table c e)) ∧
      ∀ parentBinder body parentEnv value updated,
        mark seedP (atom 4 parentBinder body) parentEnv →
        Degree (atom 4 parentBinder body) level →
        Assignment.Admissible (names h) parentEnv →
        names h value → Next parentEnv parentBinder value updated →
        lt value valueLimit → lt (pair body updated) pointBox →
        Truncate.Read (PlainBatch.Terminal (Coded.Terminal code) q batch)
          body updated := by
  obtain ⟨threshold,noBetween⟩ := eventualGap least pointBox
  let target := add requested (add pointBox (add valueLimit threshold))
  have pointTarget : le pointBox target :=
    le_trans (le_add_right pointBox (add valueLimit threshold))
      (le_add_left requested (add pointBox (add valueLimit threshold)))
  have tailTarget : le (add valueLimit threshold) target :=
    le_trans (le_add_left pointBox (add valueLimit threshold))
      (le_add_left requested (add pointBox (add valueLimit threshold)))
  have valueTarget : le valueLimit target :=
    le_trans (le_add_right valueLimit threshold) tailTarget
  have thresholdTarget : le threshold target :=
    le_trans (le_add_left valueLimit threshold) tailTarget
  obtain ⟨cut,table,after,above,good,history,continued,ready,safe⟩ :=
    batchAnswer selected same state records room within target
  have pointRoom : le pointBox cut := le_trans pointTarget after
  have valueRoom : le valueLimit cut := le_trans valueTarget after
  have late : le threshold cut := le_trans thresholdTarget after
  have original := good.atomic
  obtain ⟨⟨p,s,u,v,mask,keep,left,right,joint⟩,atoms⟩ := original
  obtain ⟨bound,code,small,matching⟩ :=
    Coded.encodeTable joint atoms.tableAtoms
  refine ⟨cut,table,bound,code,
    le_trans (le_add_right requested (add pointBox (add valueLimit threshold))) after,
    pointRoom,valueRoom,above,good,history,continued,small,matching,?_⟩
  intro parentBinder body parentEnv value updated marked parentRank typed domain next
    valueSmall query
  apply good.positiveBatchBody (Batch.atRank state records) marked parentRank inside
    typed domain next (lt_of_lt_of_le valueSmall valueRoom) query pointRoom
    (fun c e wf admitted small => matching c e wf admitted
      (lt_of_lt_of_le small pointRoom))
  · intro key added
    exact OwnResponses.OwnReady.lower (ready key added) pointTarget
  · intro actual p s u v actualRoom source left right joint key added
      i other env small admitted origin
    exact safe actual p s u v actualRoom source left right joint key added
      i other env (lt_of_lt_of_le small pointTarget) admitted origin
  · exact noBetween cut late

#print axioms Family.positiveBatchBody
#print axioms batchParentBodies
end LTF.RULES.RankTail.FiniteRefutation.Pinned
