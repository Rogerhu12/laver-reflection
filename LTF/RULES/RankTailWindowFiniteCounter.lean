import LTF.RULES.RankTailFiniteExit
import LTF.RULES.RankTailWindowObstruction

/-! Consume genuine finite counterrequests before the first failed
window of the same unrestricted coded candidate. Negative endpoints
use their own lower windows. No second-table matching is assumed.
The value bound is retained; selector permission at the original
displayed head is not inferred. -/
namespace LTF.RULES.RankTail.FiniteExit
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z challenge : M}
variable {seed n start bottom i body originEnv key q : M}

theorem negativeAtPrefix
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (formed : WF body) (rank : Degree (atom 4 i body) q)
    (earlier : ∀ j, lt j q → MajorWindow.Valid (Coded.Terminal z) h plan j)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (negative : Windows.Source h s plan top key) :
    FiniteTests.Counter (Coded.Terminal z) h
      (prefixWitnessLimit bottom) i originEnv body := by
  obtain ⟨otherBody,otherEnv,window,marked,wf,typed,otherRank,
    inside,atWindow,point,otherGraph⟩ :=
    Windows.universalSource negative origin rank
  obtain ⟨value,domain,allowed,otherUpdate,otherNext,forced⟩ :=
    ((source (atom 4 i otherBody) otherEnv (.inr marked)).2.2.2
      i otherBody q rfl otherRank).2 marked
  have qInside : le q n := le_trans (.inl inside) within
  have sourceSmall : lt (pair (atom 4 i otherBody) otherEnv) bottom :=
    lt_of_lt_of_le point (built.belowFirst qInside atWindow atBottom)
  have valueSmall := BoundedResponses.selectorBelow sourceSmall allowed
  have room : le window (S (add seed window)) :=
    le_trans (le_add_left seed window) (.inl (lt_succ_self _))
  have sourcePoint := lt_of_lt_of_le point room
  have covered : ∀ j, lt j q → ∀ win, Lookup plan j win →
      lt (pair otherBody otherUpdate) win := by
    intro j lower win read
    have cover := built.coverBelow lower qInside atWindow read
    exact (cover.2 i otherBody otherBody otherEnv otherEnv sourcePoint sourcePoint
      value allowed otherUpdate otherUpdate otherNext otherNext).2.1
  have updatedTyped := Assignment.preserves typed domain otherNext.1
  obtain ⟨u,left⟩ := RankSlice.clip p q
  obtain ⟨v,right⟩ := RankSlice.clip s q
  have signs := candidate.sliceSigns source left right (.inl inside)
    updatedTyped covered
  have rows := MajorWindow.lowAt
    earlier covered updatedTyped
  obtain ⟨bodyRank,bodyDegree⟩ := KeyDegree.total otherBody
  have member : RankBoolean.Hull q otherBody :=
    RankBoolean.base ⟨wf,bodyRank,bodyDegree,
      KeyDegree.forallBody wf otherRank bodyDegree⟩
  have denied : ¬ Truncate.Read (Coded.Terminal z) otherBody otherUpdate := by
    intro yes
    exact (RowRead.readTail (Coded.terminalDefined z) left right
      (Coded.atomicAt z otherUpdate) rows.1 rows.2.1 rows.2.2
      signs member forced).mp yes
  obtain ⟨updated,next⟩ := Choice.nextExists originEnv i value
  obtain ⟨bodyKey,originalBody,negativeBody⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads formed origin otherGraph next otherNext
  exact ⟨value,updated,valueSmall,domain,next,fun yes =>
    denied ((Truncate.readAt negativeBody).mpr
      ((Truncate.readAt originalBody).mp yes))⟩

/-- Consume both actual endpoint branches by PA induction on the
existing internal Horn derivation. No full update-box agreement is
supplied by the caller. -/
theorem counterAtPrefix
    {rows ceiling nodes points base syntaxCut : M}
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (earlier : ∀ j, lt j ceiling → MajorWindow.Valid (Coded.Terminal z) h plan j)
    (records : ∀ a, lt a syntaxCut → bit base a →
      Endpoint (Coded.Terminal z) h s plan top rows ceiling bottom i originEnv a)
    (tested : InternalHorn.Derived
      (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv)
      base syntaxCut body) :
    FiniteTests.Counter (Coded.Terminal z) h
      (prefixWitnessLimit nodes) i originEnv body := by
  have valueRoom : le (prefixWitnessLimit bottom) (prefixWitnessLimit nodes) :=
    witnessLimitBelow budget.1 budget.1
  apply InternalHorn.invariant
    (FiniteTests.counterDefined (Coded.terminalDefined z) h
      (prefixWitnessLimit nodes) i originEnv) ?_ ?_ tested
  · intro a small present
    rcases records a small present with direct | negative
    · exact direct.counter budget
    · obtain ⟨formed,degree,key,rank,inside,point,origin,actual⟩ := negative
      obtain ⟨value,updated,short,domain,next,denied⟩ :=
        negativeAtPrefix candidate source built within atBottom
          formed rank (fun j below => earlier j (lt_of_lt_of_le below inside)) origin actual
      exact ⟨value,updated,lt_of_lt_of_le short valueRoom,domain,next,denied⟩
  · intro a b parent small rule firstCounter secondCounter
    obtain ⟨child,equal,edge⟩ := rule
    have same : a = child := (pair_inj equal).1
    exact edge.counter (Coded.terminalDefined z) (same ▸ firstCounter)

/-- The actual unrestricted Best supplies all finite counterrequests.
BadTail is followed through the existing finite descent; a false
head does not turn its false tail into a failed implication. -/
theorem falseAtPrefix
    {rows nodes points r : M}
    (best : Coded.Best h p s plan top bound z)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r top)
    (earlier : ∀ j, lt j r → MajorWindow.Valid (Coded.Terminal z) h plan j)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Truncate.Read (Coded.Terminal z) (atom 4 i body) originEnv) :
    FiniteTests.Counter (Coded.Terminal z) h
      (prefixWitnessLimit nodes) i originEnv body := by
  obtain ⟨base,tests,records,derived,closed,present⟩ :=
    fromFalse best built within atBottom keys catalog formed rank
      lower (le_refl r) origin point denied
  exact counterAtPrefix best.member source built within atBottom budget earlier
    (fun a _ hit => ((records a).mp hit).2)
    ((derived body).mp present)


/-- The earlier API retains its exact original first-row hypothesis. -/
theorem negativeBeforeFirst
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (formed : WF body) (rank : Degree (atom 4 i body) q)
    (below : lt q first.degree)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (negative : Windows.Source h s plan top key) :
    FiniteTests.Counter (Coded.Terminal z) h
      (prefixWitnessLimit bottom) i originEnv body := by
  exact negativeAtPrefix candidate source built within atBottom formed rank
    (fun j lower => first.earlier j (lt_trans lower below)) origin negative

theorem counterBeforeFirst
    {rows ceiling nodes points base syntaxCut : M}
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (lower : lt ceiling first.degree)
    (records : ∀ a, lt a syntaxCut → bit base a →
      Endpoint (Coded.Terminal z) h s plan top rows ceiling bottom i originEnv a)
    (tested : InternalHorn.Derived
      (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv)
      base syntaxCut body) :
    FiniteTests.Counter (Coded.Terminal z) h
      (prefixWitnessLimit nodes) i originEnv body := by
  exact counterAtPrefix candidate source built within atBottom budget
    (fun j below => first.earlier j (lt_trans below lower)) records tested

theorem falseBeforeFirst
    {rows nodes points r : M}
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (best : Coded.Best h p s plan top bound z)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r first.degree)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Truncate.Read (Coded.Terminal z) (atom 4 i body) originEnv) :
    FiniteTests.Counter (Coded.Terminal z) h
      (prefixWitnessLimit nodes) i originEnv body := by
  exact falseAtPrefix best source built within atBottom keys catalog budget formed rank
    (lt_trans lower first.below)
    (fun j below => first.earlier j (lt_trans below lower)) origin point denied

#print axioms negativeAtPrefix
#print axioms counterAtPrefix
#print axioms falseAtPrefix
#print axioms negativeBeforeFirst
#print axioms counterBeforeFirst
#print axioms falseBeforeFirst
end LTF.RULES.RankTail.FiniteExit
