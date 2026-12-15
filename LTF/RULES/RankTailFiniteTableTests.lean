import LTF.RULES.RankTailFiniteExit
import LTF.RULES.RankTailConditionalResponses

/-! Replay a finite exit inside one actual lower table.
Only the original catalogue observations are retained. Updated body
queries use the table's own coherence and Boolean laws; they need
not match the proposed universal reading. -/
namespace LTF.RULES.RankTail.FiniteTableTests
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h rows nodes points table sourceCut i originEnv body parent child u v : M}

/-- Agreement is required only on the old finite observations. -/
def Agrees (P : M → Prop) (h nodes table : M) :=
  ∀ c e, WF c → Assignment.Admissible (names h) e →
    lt (pair c e) nodes → (Read P c e ↔ mark table c e)

def Counter (h values table i originEnv body : M) :=
  ∃ value updated, lt value values ∧ names h value ∧
    Next originEnv i value updated ∧ ¬ mark table body updated

theorem counterDefined (h values table i originEnv : M) :
    Definable (Counter h values table i originEnv) := by
  unfold Definable Counter
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_lt (dt_var 1) (dt_const values))
    (dp_and (app₁ (Tower.defined h) (dt_var 1))
      (dp_and (nextDef (dt_const originEnv) (dt_const i) (dt_var 1) (dt_var 0))
        (dp_not (dp_mark (dt_const table) (dt_var 2) (dt_var 0)))))

private theorem ownBodyKey {a env value updated key : M}
    (formed : WF body)
    (root : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (aliasHead : Key.Graph (num 0) env (atom 4 i a) key)
    (lookup : Lookup env i value) (next : Next originEnv i value updated) :
    ∃ bodyKey, Key.Graph (num 0) updated body bodyKey ∧
      Key.Graph (num 0) env a bodyKey := by
  obtain ⟨scope,protectedKey,header,adds,sourceBody⟩ := root.all
  have alignedHead : Key.Graph (num 0) env (atom 4 i a)
      (atom 4 (Key.boundKey i) protectedKey) := by
    rw [header] at aliasHead
    exact aliasHead
  obtain ⟨other,otherScope,shape,otherAdds,otherBody⟩ := alignedHead.outputAll
  have sameBody : a = other := (pair_inj (pair_inj (pair_inj shape).2).2).1
  subst other
  have aligned := otherBody.changeScope
    (fun index => (otherAdds index).trans (adds index).symm)
  have unchanged : Assignment.Change env i value env :=
    ⟨lookup,fun _ _ _ read => read⟩
  obtain ⟨firstKey,first⟩ := Key.total updated body (num 0)
  obtain ⟨secondKey,second⟩ := Key.total env a (num 0)
  have same := Key.release formed adds next.1 unchanged sourceBody aligned first second
  exact ⟨firstKey,first,same.symm ▸ second⟩

/-- A direct exit needs agreement at its old tail only. -/
theorem directCounter
    (budget : BoundedResponses.Budget sourceCut rows nodes points)
    (joint : GlobalFiniteTable h u v points table)
    (matching : Agrees P h nodes table)
    (typed : Assignment.Admissible (names h) originEnv)
    (point : lt (pair (atom 4 i body) originEnv) nodes)
    (failed : FiniteTests.Direct P h rows i originEnv body) :
    Counter h (prefixWitnessLimit nodes) table i originEnv body := by
  obtain ⟨formed,head,tail,env,key,row,law,admitted,root,aliasHead,denied⟩ := failed
  have tailPoint := (budget.2.2.1 head tail env row).2
  rcases law with ⟨j,name,a,shape,wf,safe,sub⟩ | ⟨j,a,shape,tailShape,wf⟩
  · subst head
    have binders := Patch.sameBinder root aliasHead
    subst j
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup env name
    have below := BoundedResponses.lookupBelow (budget.headPoint row) lookup
    obtain ⟨updated,next⟩ := Choice.nextExists originEnv i value
    have domain := admitted name value lookup
    have query := budget.allUpdates i body originEnv value updated point below next
    obtain ⟨bodyKey,first,second⟩ :=
      Patch.instantiateAlias formed wf root aliasHead safe sub lookup next
    refine ⟨value,updated,below,domain,next,?_⟩
    intro yes
    have observed := (joint.2 body updated tail env bodyKey query
      (lt_of_lt_of_le tailPoint budget.2.1) formed (RawTree.substWF wf sub)
      (Assignment.preserves typed domain next.1) admitted first second).mp yes
    exact denied ((matching tail env (RawTree.substWF wf sub) admitted tailPoint).mpr observed)
  · subst head tail
    have binders := Patch.sameBinder root aliasHead
    subst j
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup env i
    have below := BoundedResponses.lookupBelow (budget.headPoint row) lookup
    obtain ⟨updated,next⟩ := Choice.nextExists originEnv i value
    have domain := admitted i value lookup
    have query := budget.allUpdates i body originEnv value updated point below next
    obtain ⟨bodyKey,first,second⟩ := ownBodyKey formed root aliasHead lookup next
    refine ⟨value,updated,below,domain,next,?_⟩
    intro yes
    have observed := (joint.2 body updated a env bodyKey query
      (lt_of_lt_of_le tailPoint budget.2.1) formed wf
      (Assignment.preserves typed domain next.1) admitted first second).mp yes
    exact denied ((matching a env wf admitted tailPoint).mpr observed)

/-- A distribution edge uses its old guard, then transports both
bodies at the same actual update. No updated point is matched to P. -/
theorem stepCounter
    (budget : BoundedResponses.Budget sourceCut rows nodes points)
    (joint : GlobalFiniteTable h u v points table)
    (matching : Agrees P h nodes table)
    (typed : Assignment.Admissible (names h) originEnv)
    (point : lt (pair (atom 4 i parent) originEnv) nodes)
    (edge : FiniteTests.Step P h rows i originEnv parent child)
    (failed : Counter h (prefixWitnessLimit nodes) table i originEnv child) :
    Counter h (prefixWitnessLimit nodes) table i originEnv parent := by
  obtain ⟨left,a,b,env,key,shape,wl,wc,row,wa,wb,fresh,admitted,
    root,aliasHead,condition⟩ := edge
  obtain ⟨otherLeft,otherRight,targetKey,otherShape,rootTarget,aliasTarget⟩ :=
    Conditional.rightHead root aliasHead
  have shapes := shape.symm.trans otherShape
  have rightEqual : child = otherRight :=
    (pair_inj (pair_inj (pair_inj shapes).2).2).1
  subst otherRight
  obtain ⟨value,updated,below,domain,next,no⟩ := failed
  obtain ⟨aliasUpdate,aliasNext⟩ := Choice.nextExists env i value
  have rootQuery := budget.allUpdates i parent originEnv value updated point below next
  have aliasQuery := budget.allUpdates i (atom 3 a b) env value aliasUpdate
    (budget.headPoint row) below aliasNext
  have rootTyped := Assignment.preserves typed domain next.1
  have aliasTyped := Assignment.preserves admitted domain aliasNext.1
  have formed : WF parent := shape.symm ▸ RawTree.wfImpIntro wl wc
  have guardNode : lt (pair a env) nodes :=
    MultiArchiveMax.pointSmall (le_of_lt (Choice.leftSmall 3 a (atom 4 i b)))
      (budget.2.2.1 _ _ _ row).2
  have guardPoint : lt (pair a aliasUpdate) points :=
    MultiArchiveMax.pointSmall (le_of_lt (Choice.leftSmall 3 a b)) aliasQuery
  have guard : mark table a aliasUpdate :=
    (ConditionalResponses.tableFresh joint wa fresh aliasNext.1 admitted aliasTyped
      (lt_of_lt_of_le guardNode budget.2.1) guardPoint).mp
        ((matching a env wa admitted guardNode).mp condition)
  obtain ⟨bodyKey,sourceBody,aliasBody⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads formed root aliasHead next aliasNext
  obtain ⟨childKey,sourceChild,aliasChild⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads wc rootTarget aliasTarget next aliasNext
  have childPoint : lt (pair child updated) points := by
    rw [shape] at rootQuery
    exact MultiArchiveMax.pointSmall
      (le_of_lt (Choice.rightSmall 3 left child)) rootQuery
  have targetPoint : lt (pair b aliasUpdate) points :=
    MultiArchiveMax.pointSmall (le_of_lt (Choice.rightSmall 3 a b)) aliasQuery
  refine ⟨value,updated,below,domain,next,?_⟩
  intro yes
  have displayed := (joint.2 parent updated (atom 3 a b) aliasUpdate bodyKey
    rootQuery aliasQuery formed (RawTree.wfImpIntro wa wb) rootTyped aliasTyped
    sourceBody aliasBody).mp yes
  have target := (ConditionalResponses.tableImplication joint aliasTyped aliasQuery).mp
    displayed guard
  exact no ((joint.2 child updated b aliasUpdate childKey childPoint targetPoint
    wc wb rootTyped aliasTyped sourceChild aliasChild).mpr target)

variable {seed n start plan top bottom challenge p s ceiling : M}

/-- A real negative source supplies its actual false body in the
table. This branch uses no matching with the proposed reading. -/
theorem negativeCounter
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (left : RankSlice.Slice p ceiling u) (right : RankSlice.Slice s ceiling v)
    (joint : GlobalFiniteTable h u v points table)
    (typed : Assignment.Admissible (names h) originEnv)
    (failed : FiniteExit.Negative h s plan top ceiling bottom i originEnv body) :
    Counter h (prefixWitnessLimit nodes) table i originEnv body := by
  obtain ⟨formed,q,key,rank,rankRoom,point,origin,negative⟩ := failed
  obtain ⟨otherBody,otherEnv,window,marked,otherWF,admitted,
      otherRank,smaller,atWindow,sourcePoint,otherGraph⟩ :=
    Windows.universalSource negative origin rank
  have room : le q n := le_trans (le_of_lt smaller) within
  have sourceSmall : lt (pair (atom 4 i otherBody) otherEnv) bottom :=
    lt_of_lt_of_le sourcePoint (built.belowFirst room atWindow first)
  obtain ⟨value,domain,selected,otherUpdate,otherNext,forced⟩ :=
    ((source (atom 4 i otherBody) otherEnv (.inr marked)).2.2.2
      i otherBody q rfl otherRank).2 marked
  have below := BoundedResponses.selectorBelow
    (budget.sourcePoint sourceSmall) selected
  obtain ⟨updated,next⟩ := Choice.nextExists originEnv i value
  have rootQuery := budget.allUpdates i body originEnv value updated
    (budget.sourcePoint point) below next
  have otherQuery := budget.allUpdates i otherBody otherEnv value otherUpdate
    (budget.sourcePoint sourceSmall) below otherNext
  have originalTyped := Assignment.preserves typed domain next.1
  have otherTyped := Assignment.preserves admitted domain otherNext.1
  have denied : ¬ mark table otherBody otherUpdate := fun yes =>
    (joint.forces otherTyped otherQuery
      (FiniteMarked.TailForces.onHigher forced rankRoom left right)).mp yes
  obtain ⟨bodyKey,originalBody,negativeBody⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads formed origin otherGraph next otherNext
  exact ⟨value,updated,below,domain,next,fun yes =>
    denied ((joint.2 body updated otherBody otherUpdate bodyKey rootQuery otherQuery
      formed otherWF originalTyped otherTyped originalBody negativeBody).mp yes)⟩

variable {base syntaxCut : M}

/-- The complete internal derivation is replayed in the actual
table. Every endpoint and every edge keep the same value and update. -/
theorem counter
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (left : RankSlice.Slice p ceiling u) (right : RankSlice.Slice s ceiling v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : Agrees P h nodes table)
    (typed : Assignment.Admissible (names h) originEnv)
    (heads : ∀ a, lt a syntaxCut → lt (pair (atom 4 i a) originEnv) nodes)
    (records : ∀ a, lt a syntaxCut → bit base a →
      FiniteExit.Endpoint P h s plan top rows ceiling bottom i originEnv a)
    (tested : InternalHorn.Derived
      (FiniteTests.Rule P h rows i originEnv) base syntaxCut body) :
    Counter h (prefixWitnessLimit nodes) table i originEnv body := by
  apply InternalHorn.invariant
    (counterDefined h (prefixWitnessLimit nodes) table i originEnv) ?_ ?_ tested
  · intro a small hit
    rcases records a small hit with direct | negative
    · exact directCounter budget joint matching typed (heads a small) direct
    · exact negativeCounter built within first budget source left right joint typed negative
  · intro firstChild secondChild parent small rule firstCounter secondCounter
    obtain ⟨child,equal,edge⟩ := rule
    have same : firstChild = child := (pair_inj equal).1
    exact stepCounter budget joint matching typed (heads parent small) edge
      (same ▸ firstCounter)

/-- Retaining the original observations suffices to contradict the
actual positive body force. The larger query box is used only by
the real table, never by the proposed reading. -/
theorem exclude
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i body) originEnv)
    (rank : Degree (atom 4 i body) ceiling)
    (typed : Assignment.Admissible (names h) originEnv)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p ceiling u) (right : RankSlice.Slice s ceiling v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : Agrees P h nodes table)
    (records : ∀ a, lt a (S body) → bit base a →
      FiniteExit.Endpoint P h s plan top rows ceiling bottom i originEnv a)
    (tested : InternalHorn.Derived
      (FiniteTests.Rule P h rows i originEnv) base (S body) body) : False := by
  have heads : ∀ a, lt a (S body) →
      lt (pair (atom 4 i a) originEnv) nodes := by
    intro a small
    rcases lt_succ.mp small with less | equal
    · exact MultiArchiveMax.pointSmall
        (le_of_lt (Conditional.headSmall i less)) (budget.sourcePoint point)
    · subst a
      exact budget.sourcePoint point
  obtain ⟨value,updated,below,domain,next,no⟩ :=
    counter built within first budget source left right joint matching typed heads records tested
  have query := budget.allUpdates i body originEnv value updated
    (budget.sourcePoint point) below next
  exact no (FiniteResponses.parentResponse source marked rank typed domain
    (.inl (lt_of_lt_of_le below large)) next left right joint query)

#print axioms directCounter
#print axioms stepCounter
#print axioms negativeCounter
#print axioms counter
#print axioms exclude
end LTF.RULES.RankTail.FiniteTableTests
