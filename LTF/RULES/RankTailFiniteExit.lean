import LTF.RULES.RankTailFiniteTests
import LTF.RULES.RankTailFiniteNegativeTests
import LTF.RULES.RankTailFalseAlternative
import LTF.RULES.RankTailFiniteCatalogue
import LTF.RULES.DistSyntax

/-! Finite exits for one actual coded maximum.
A false universal is followed through a genuine bounded raw
counterrequest. Distribution projects to a proper right child at
the original assignment. Endpoints are failed instantiation/self
rows or real negative window sources. The endpoint keeps its actual
source-point bound and its degree below the original head.
No matching with a lower table is asserted by this descent. -/
namespace LTF.RULES.RankTail.FiniteExit
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s plan top bound z rows ceiling bottom i originEnv body base syntaxCut : M}

def Negative (h s plan top ceiling bottom i originEnv body : M) :=
  WF body ∧ ∃ degree key,
    Degree (atom 4 i body) degree ∧ le degree ceiling ∧
    lt (pair (atom 4 i body) originEnv) bottom ∧
    Key.Graph (num 0) originEnv (atom 4 i body) key ∧
    Windows.Source h s plan top key

def Endpoint (P : M → Prop)
    (h s plan top rows ceiling bottom i originEnv body : M) :=
  FiniteTests.Direct P h rows i originEnv body ∨
    Negative h s plan top ceiling bottom i originEnv body

theorem negativeDefined (h s plan top ceiling bottom i originEnv : M) :
    Definable (Negative h s plan top ceiling bottom i originEnv) := by
  unfold Definable Negative atom le
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₂ KeyDegree.defined
    | apply app₄ Key.defGraph
    | apply app₁ (Windows.sourceDefined h s plan top)
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_or
    | apply dp_and
    | apply dp_ex

theorem endpointDefined (predicate : Definable P)
    (h s plan top rows ceiling bottom i originEnv : M) :
    Definable (Endpoint P h s plan top rows ceiling bottom i originEnv) :=
  dp_or (FiniteTests.directDefined predicate h rows i originEnv)
    (negativeDefined h s plan top ceiling bottom i originEnv)

/-- Both the endpoint set and the backward test closure are actual
internal finite codes, including for nonstandard syntax intervals. -/
theorem compile (predicate : Definable P)
    (h s plan top rows ceiling bottom i originEnv syntaxCut : M) :
    ∃ base tests,
      (∀ body, bit base body ↔ lt body syntaxCut ∧
        Endpoint P h s plan top rows ceiling bottom i originEnv body) ∧
      (∀ body, bit tests body ↔ InternalHorn.Derived
        (FiniteTests.Rule P h rows i originEnv) base syntaxCut body) ∧
      InternalHorn.Closed
        (FiniteTests.Rule P h rows i originEnv) base syntaxCut tests := by
  have defined : Definable (fun body => lt body syntaxCut ∧
      Endpoint P h s plan top rows ceiling bottom i originEnv body) :=
    dp_and (dp_lt (dt_var 0) (dt_const syntaxCut))
      (app₁ (endpointDefined predicate h s plan top rows ceiling bottom i originEnv)
        (dt_var 0))
  obtain ⟨base,records,_⟩ := Names.code_of defined syntaxCut (fun _ yes => yes.1)
  obtain ⟨tests,derived,closed⟩ :=
    InternalHorn.least (FiniteTests.ruleDefined predicate h rows i originEnv)
      base syntaxCut
  exact ⟨base,tests,records,derived,closed⟩

/-- The same finite maximum supplies every descent step.
The projected child's key is bounded from its actual catalogue
alias, while its original source point and degree only decrease. -/
theorem tested {seed n start r key : M}
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (records : ∀ body, bit base body ↔ lt body syntaxCut ∧
      Endpoint (Coded.Terminal z) h s plan top rows ceiling bottom i originEnv body)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r top) (rankRoom : le r ceiling)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (smallKey : lt key bound) (denied : ¬ Coded.Terminal z key)
    (smallBody : lt body syntaxCut) :
    InternalHorn.Derived
      (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base syntaxCut body := by
  let R := fun body => ∀ r key, WF body →
    Degree (atom 4 i body) r → lt r top → le r ceiling →
    Key.Graph (num 0) originEnv (atom 4 i body) key →
    lt (pair (atom 4 i body) originEnv) bottom →
    lt key bound → ¬ Coded.Terminal z key → lt body syntaxCut →
    InternalHorn.Derived
      (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base syntaxCut body
  have predicate := Coded.terminalDefined z
  have defined : Definable R := by
    unfold Definable R atom le
    repeat' first
      | apply app₁ (InternalHorn.derivedDefined
          (FiniteTests.ruleDefined predicate h rows i originEnv) base syntaxCut)
      | apply app₁ NormImages.wfDefined
      | apply app₂ KeyDegree.defined
      | apply app₄ Key.defGraph
      | apply app₁ predicate
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_lt
      | apply dp_eq
      | apply dp_or
      | apply dp_not
      | apply dp_imp
      | apply dp_all
  suffices R body from
    this r key formed rank lower rankRoom origin point smallKey denied smallBody
  apply strong_induction_on body defined
  intro body ih r key formed rank lower rankRoom origin point smallKey denied smallBody
  have atBase (endpoint : Endpoint (Coded.Terminal z)
      h s plan top rows ceiling bottom i originEnv body) :
      InternalHorn.Derived
        (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base syntaxCut body :=
    InternalHorn.fromSeed smallBody ((records body).mpr ⟨smallBody,endpoint⟩)
  rcases best.falseAlternative (RawTree.wfAllIntro i formed) rank origin
      (Truncate.universalKey origin) lower smallKey denied with negative | bad
  · exact atBase (.inr ⟨formed,r,key,rank,rankRoom,point,origin,negative⟩)
  have windowBelow (window : M) (lookup : Lookup plan r window) :
      le window bottom :=
    built.belowFirst (le_trans (le_of_lt lower) within) lookup first
  rcases bad with ⟨j,name,a,d,env,window,lookup,small,typed,wf,safe,sub,graph,no⟩ |
    ⟨j,a,b,env,window,lookup,small,typed,wa,wb,fresh,graph,condition,no⟩ |
    ⟨j,a,env,window,lookup,small,typed,wf,graph,no⟩
  · have binders := Patch.sameBinder origin graph
    subst j
    have codeSmall : lt (KeyTruth.instCode i a d) bottom :=
      lt_of_lt_of_le
        (lt_trans (fst_lt_pair (KeyTruth.instCode i a d) env) small)
        (windowBelow window lookup)
    have envSmall : lt env bottom :=
      lt_of_lt_of_le
        (lt_trans (snd_lt_pair (KeyTruth.instCode i a d) env) small)
        (windowBelow window lookup)
    have row : FiniteCut.At rows (atom 4 i a) d env :=
      (catalog (atom 4 i a) d env).mpr
        ⟨lt_trans (Choice.leftSmall 3 (atom 4 i a) d) codeSmall,
          lt_trans (Choice.rightSmall 3 (atom 4 i a) d) codeSmall,envSmall,
          .inl ⟨i,name,a,rfl,wf,safe,sub⟩⟩
    exact atBase (.inl ⟨formed,atom 4 i a,d,env,key,row,
      .inl ⟨i,name,a,rfl,wf,safe,sub⟩,typed,origin,graph,no⟩)
  · have binders := Patch.sameBinder origin graph
    subst j
    have aliasPoint : lt (pair (DistGeneral.code i a b) env) bottom :=
      lt_of_lt_of_le small (windowBelow window lookup)
    have codeSmall : lt (DistGeneral.code i a b) bottom :=
      lt_trans (fst_lt_pair (DistGeneral.code i a b) env) aliasPoint
    have envSmall : lt env bottom :=
      lt_trans (snd_lt_pair (DistGeneral.code i a b) env) aliasPoint
    have row : FiniteCut.At rows (atom 4 i (atom 3 a b))
        (atom 3 a (atom 4 i b)) env :=
      (catalog (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mpr
        ⟨lt_trans (Choice.leftSmall 3 (atom 4 i (atom 3 a b))
            (atom 3 a (atom 4 i b))) codeSmall,
          lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
            (atom 3 a (atom 4 i b))) codeSmall,envSmall,
          .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩)⟩
    obtain ⟨left,child,targetKey,shape,rootTarget,aliasTarget⟩ :=
      Conditional.rightHead origin graph
    have children : WF left ∧ WF child :=
      DistFresh.wfImpChildren (shape ▸ formed)
    have shorter : lt child body := by
      rw [shape]
      exact Choice.rightSmall 3 left child
    obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i child)
    have rootRank : Degree (atom 4 i (atom 3 left child)) r := shape ▸ rank
    have lowerDegree : lt targetDegree r :=
      DistRank.targetBelow rootRank targetRank
    have targetPoint : lt (pair (atom 4 i b) env) bottom :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Choice.rightSmall 3 a (atom 4 i b)))
        (MultiArchiveMax.pointSmall
          (le_of_lt (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
            (atom 3 a (atom 4 i b)))) aliasPoint)
    have targetSmall : lt targetKey bound :=
      keys (atom 4 i b) env targetKey targetPoint aliasTarget
    have targetDenied : ¬ Coded.Terminal z targetKey :=
      fun yes => no ((Coded.readLeaf
        (z := z) ⟨i,b,.inr (.inr rfl)⟩ aliasTarget).mpr yes)
    have originalPoint : lt (pair (atom 4 i child) originEnv) bottom :=
      MultiArchiveMax.pointSmall (le_of_lt (Conditional.headSmall i shorter)) point
    have childTest := ih child shorter targetDegree targetKey children.2
      targetRank (lt_trans lowerDegree lower)
      (le_trans (le_of_lt lowerDegree) rankRoom) rootTarget originalPoint
      targetSmall targetDenied (lt_trans shorter smallBody)
    have edge : FiniteTests.Step (Coded.Terminal z) h rows i originEnv body child :=
      ⟨left,a,b,env,key,shape,children.1,children.2,row,
        wa,wb,fresh,typed,origin,graph,condition⟩
    exact InternalHorn.fire smallBody ⟨child,rfl,edge⟩ childTest childTest
  · have binders := Patch.sameBinder origin graph
    subst j
    have aliasPoint : lt (pair (atom 4 i a) env) bottom :=
      lt_of_lt_of_le small (windowBelow window lookup)
    have headSmall : lt (atom 4 i a) bottom :=
      lt_trans (fst_lt_pair (atom 4 i a) env) aliasPoint
    have envSmall : lt env bottom :=
      lt_trans (snd_lt_pair (atom 4 i a) env) aliasPoint
    have row : FiniteCut.At rows (atom 4 i a) a env :=
      (catalog (atom 4 i a) a env).mpr
        ⟨headSmall,lt_trans (Choice.rightSmall 4 i a) headSmall,envSmall,
          .inr (.inr ⟨i,a,rfl,rfl,wf⟩)⟩
    exact atBase (.inl ⟨formed,atom 4 i a,a,env,key,row,
      .inr ⟨i,a,rfl,rfl,wf⟩,typed,origin,graph,no⟩)

/-- Start from a literal false whole-head reading. No validity
assumption about any earlier rule row is needed. -/
theorem fromFalse {seed n start r key : M}
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r top) (rankRoom : le r ceiling)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Read (Coded.Terminal z) (atom 4 i body) originEnv) :
    ∃ base tests,
      (∀ a, bit base a ↔ lt a (S body) ∧
        Endpoint (Coded.Terminal z) h s plan top rows ceiling bottom i originEnv a) ∧
      (∀ a, bit tests a ↔ InternalHorn.Derived
        (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base (S body) a) ∧
      InternalHorn.Closed
        (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base (S body) tests ∧
      bit tests body := by
  obtain ⟨base,tests,records,derived,closed⟩ :=
    compile (Coded.terminalDefined z) h s plan top rows ceiling bottom i originEnv (S body)
  have no : ¬ Coded.Terminal z key :=
    fun yes => denied ((Coded.readLeaf
      (z := z) ⟨i,body,.inr (.inr rfl)⟩ origin).mpr yes)
  exact ⟨base,tests,records,derived,closed,(derived body).mpr
    (tested best built within first keys catalog records formed rank lower
      rankRoom origin point (keys _ _ _ point origin) no (lt_succ_self body))⟩

/-- Both endpoint branches are consumed by the same actual Mask and
strict-ceiling table. The catalogue budget covers all direct lookup
values and every true negative-source selector value. -/
theorem counter {seed n start nodes points challenge u v table : M}
    (predicate : Definable P)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (left : RankSlice.Slice p ceiling u) (right : RankSlice.Slice s ceiling v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) points → (Read P c e ↔ mark table c e))
    (records : ∀ body, lt body syntaxCut → bit base body →
      Endpoint P h s plan top rows ceiling bottom i originEnv body)
    (tested : InternalHorn.Derived
      (FiniteTests.Rule P h rows i originEnv) base syntaxCut body) :
    FiniteTests.Counter P h (prefixWitnessLimit nodes) i originEnv body := by
  have box : Windows.Box bottom points := by
    intro binder a b e f atFirst atSecond value selected updated other next nextOther
    have queries := budget.box binder a b e f
      (budget.sourcePoint atFirst) (budget.sourcePoint atSecond)
      value selected updated other next nextOther
    exact ⟨BoundedResponses.selectorBelow atSecond selected,queries.2⟩
  have valueRoom : le (prefixWitnessLimit bottom) (prefixWitnessLimit nodes) :=
    witnessLimitBelow budget.1 budget.1
  apply InternalHorn.invariant
    (FiniteTests.counterDefined predicate h (prefixWitnessLimit nodes) i originEnv)
    ?_ ?_ tested
  · intro body small present
    rcases records body small present with direct | negative
    · exact direct.counter budget
    · obtain ⟨formed,q,key,rank,rankRoom,point,origin,negativeSource⟩ := negative
      obtain ⟨value,updated,below,domain,next,no⟩ :=
        FiniteTests.negativeCounter built within first box source left right joint
          matching formed rank rankRoom origin point negativeSource
      exact ⟨value,updated,lt_of_lt_of_le below valueRoom,domain,next,no⟩
  · intro first second parent small rule firstCounter secondCounter
    obtain ⟨child,equal,edge⟩ := rule
    have same : first = child := (pair_inj equal).1
    exact edge.counter predicate (same ▸ firstCounter)

/-- A tested positive source is impossible once that very reading
matches one actual lower table on the fixed update box. This is the
remaining matching obligation, not an inferred property of Best. -/
theorem exclude {seed n start nodes points challenge u v table : M}
    (predicate : Definable P)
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
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) points → (Read P c e ↔ mark table c e))
    (records : ∀ body, lt body syntaxCut → bit base body →
      Endpoint P h s plan top rows ceiling bottom i originEnv body)
    (tested : InternalHorn.Derived
      (FiniteTests.Rule P h rows i originEnv) base syntaxCut body) : False := by
  obtain ⟨value,updated,below,domain,next,no⟩ :=
    counter predicate built within first budget source left right joint matching records tested
  have query := budget.allUpdates i body originEnv value updated
    (budget.sourcePoint point) below next
  have yes := FiniteResponses.parentResponse source marked rank typed domain
    (.inl (lt_of_lt_of_le below large)) next left right joint query
  have formed : WF body := NormImages.wfAll (source.formed (.inl marked))
  exact no ((matching body updated formed
    (Assignment.preserves typed domain next.1) query).mpr yes)

#print axioms compile
#print axioms tested
#print axioms fromFalse
#print axioms counter
#print axioms exclude
end LTF.RULES.RankTail.FiniteExit
