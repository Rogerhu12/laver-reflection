import LTF.RULES.RankTailPinnedSources
import LTF.RULES.RankTailGapPatch

/-! Consume the actual source gap in the pinned family. A positive
parent already adjoined to the fixed seed has a true patched body at
each sufficiently bounded actual update. The same old table supplies
the encoding, the selected own clauses, and both strict slice signs. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open Choice (Next)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph a d requested tableCode code pointBox minimum : M}

/-- This statement retains the actual table supplied by the caller.
Its Mask representation is only unpacked; no new response table,
source code, or logical completion hypothesis is selected. -/
theorem Family.positivePatchedBody
    (good : Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested tableCode)
    {binder rootBody rootEnv parentBinder body parentEnv value updated : M}
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) q)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (marked : mark seedP (atom 4 parentBinder body) parentEnv)
    (parentRank : Degree (atom 4 parentBinder body) minimum)
    (inside : le minimum r)
    (typed : Assignment.Admissible (names h) parentEnv)
    (domain : names h value) (next : Next parentEnv parentBinder value updated)
    (allowed : lt value requested)
    (query : lt (pair body updated) pointBox)
    (boxRoom : le pointBox requested)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) pointBox →
        (Truncate.Read (Coded.Terminal code) c e ↔ mark tableCode c e))
    (gap : ∀ i body env degree,
      lt (pair (atom 4 i body) env) pointBox → WF body →
      Assignment.Admissible (names h) env → Degree (atom 4 i body) degree →
      lt q degree → lt degree minimum →
      ¬ Occurs h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d (pair (atom 4 i body) env) requested) :
    Truncate.Read (Patch.Terminal (Coded.Terminal code) q chosen) body updated := by
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,source,keep,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩ := good
  have missing : ∀ i other env degree,
      lt (pair (atom 4 i other) env) pointBox → WF other →
      Assignment.Admissible (names h) env →
      Degree (atom 4 i other) degree → lt q degree → lt degree minimum →
      ¬ mark p (atom 4 i other) env := by
    intro i other env degree small wf admitted atDegree higher lower hit
    have lowerR : lt degree r := lt_of_lt_of_le lower inside
    have member : RankSlice.Family r (atom 4 i other) :=
      ⟨RawTree.wfAllIntro i wf,degree,atDegree,lowerR⟩
    have inSlice := left.keeps member hit
    exact gap i other env degree small wf admitted atDegree higher lower
      ⟨atom 4 i other,env,tableCode,actual,p,s,u,v,rfl,inSlice,
        large,above,goalRoom,windowRoom,box,source,keep,left,right,joint,atoms,
        history,record,positive,negative,ready,safe⟩
  have safeHere : ResponsePrefixes.NoNegativeBelow h pointBox s chosen := by
    intro i other env small admitted graph
    exact safe i other env (lt_of_lt_of_le small boxRoom) admitted graph
  obtain ⟨localP,localLeft⟩ := RankSlice.clip p minimum
  obtain ⟨localS,localRight⟩ := RankSlice.clip s minimum
  exact GapPatch.positive (Coded.terminalDefined code) source left right joint
    localLeft localRight inside formed rank origin (keep.1 _ _ marked) parentRank
    (.inl (lt_of_lt_of_le allowed large)) domain next
    (Assignment.preserves typed domain next.1)
    query (le_trans boxRoom large) matching
    (OwnResponses.OwnReady.lower ready boxRoom) (Coded.atomicAt code updated)
    missing safeHere

/-- Leastness is consumed before the later response is chosen.
One threshold handles every actual Mask representation and every
encoding of its same table at this already fixed body query. -/
theorem patchedBodyEventually
    {binder rootBody rootEnv parentBinder body parentEnv value updated : M}
    (least : ∀ degree, lt degree minimum →
      ¬ PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d degree)
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) q)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (marked : mark seedP (atom 4 parentBinder body) parentEnv)
    (parentRank : Degree (atom 4 parentBinder body) minimum)
    (inside : le minimum r)
    (typed : Assignment.Admissible (names h) parentEnv)
    (domain : names h value) (next : Next parentEnv parentBinder value updated) :
    ∃ pointBox bound, lt (pair body updated) pointBox ∧
      ∀ requested tableCode code, le bound requested →
        Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d requested tableCode →
        (∀ c e, WF c → Assignment.Admissible (names h) e →
          lt (pair c e) pointBox →
            (Truncate.Read (Coded.Terminal code) c e ↔ mark tableCode c e)) →
        Truncate.Read (Patch.Terminal (Coded.Terminal code) q chosen) body updated := by
  let pointBox := S (pair body updated)
  obtain ⟨threshold,noBetween⟩ := eventualGap least pointBox
  let bound := S (add value (add pointBox threshold))
  refine ⟨pointBox,bound,lt_succ_self _,?_⟩
  intro requested tableCode code large good matching
  have valueSmall : lt value requested :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right value (add pointBox threshold)) (lt_succ_self _)) large
  have rest : le (add pointBox threshold) requested :=
    le_trans
      (le_trans (le_add_left value (add pointBox threshold)) (.inl (lt_succ_self _))) large
  have room : le pointBox requested := le_trans (le_add_right pointBox threshold) rest
  have after : le threshold requested := le_trans (le_add_left pointBox threshold) rest
  exact good.positivePatchedBody formed rank origin marked parentRank inside typed
    domain next valueSmall (lt_succ_self _) room matching (noBetween requested after)

#print axioms Family.positivePatchedBody
#print axioms patchedBodyEventually
end LTF.RULES.RankTail.FiniteRefutation.Pinned
