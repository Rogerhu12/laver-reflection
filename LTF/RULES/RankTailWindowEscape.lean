import LTF.RULES.RankTailWindowObstruction
import LTF.RULES.RankTailFiniteMarked

/-! A negative source in its own lower-rank window supplies a real
counter update in the proposed reading. No inverse universal law is
used. If that actual value is also permitted at the displayed target,
the positive source can answer it within the failed major's window.

Consequently the remaining alias branch carries an actual counter
whose value is outside the displayed selector. This is weaker than
moving the negative source, and does not assert a new small witness. -/
namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z raised chosen b : M}

/-- A real positive source answers a value permitted at any small
anchor with the same binder. The anchor is only used for the actual
selector and update box; it is not asserted as a source. -/
theorem sourceAtSelector
    {seed n start bottom q window i a aliasEnv key anchorBody anchorEnv value : M}
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source h s plan top chosen)
    (earlier : ∀ j, lt j q →
      MajorWindow.Valid (edited h p plan top raised chosen z) h plan j)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) aliasEnv (atom 4 i a) key)
    (rank : Degree (atom 4 i a) q)
    (anchor : lt (pair (atom 4 i anchorBody) anchorEnv) window)
    (domain : names h value)
    (allowed : chart selector i anchorBody anchorEnv value) :
    ∃ body env updated, WF body ∧
      Key.Graph (num 0) env (atom 4 i body) key ∧
      Next env i value updated ∧
      Truncate.Read (edited h p plan top raised chosen z) body updated := by
  obtain ⟨body,env,actualWindow,marked,wf,typed,degree,
    below,actualAt,point,graph⟩ := Windows.universalSource origin head rank
  have same : actualWindow = window := Diagonal.unique actualAt atWindow
  subst actualWindow
  have qInside : le q n := le_trans (.inl below) within
  have positive : lt (num 0) q :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 16)) (universalDegreeLower rank)
  have room : le window (S (add seed window)) :=
    le_trans (le_add_left seed window) (.inl (lt_succ_self _))
  have sourcePoint := lt_of_lt_of_le point room
  have anchorPoint := lt_of_lt_of_le anchor room
  obtain ⟨updated,next⟩ := Choice.nextExists env i value
  obtain ⟨anchorUpdated,anchorNext⟩ := Choice.nextExists anchorEnv i value
  have atZero := built.coverBelow positive qInside atWindow atBottom
  have limit := atZero.2 i body anchorBody env anchorEnv sourcePoint anchorPoint
    value allowed updated anchorUpdated next anchorNext
  have valueSmall : lt value b := lt_of_lt_of_le limit.1 (le_trans atZero.1 large)
  have covered : ∀ j, lt j q → ∀ w, Lookup plan j w →
      lt (pair body updated) w := by
    intro j lower w read
    have cover := built.coverBelow lower qInside atWindow read
    exact (cover.2 i body anchorBody env anchorEnv sourcePoint anchorPoint
      value allowed updated anchorUpdated next anchorNext).2.1
  have updatedTyped := Assignment.preserves typed domain next.1
  obtain ⟨u,left⟩ := RankSlice.clip p q
  obtain ⟨v,right⟩ := RankSlice.clip s q
  have signs := editedSigns (raised := raised) candidate source left right
    (.inl below) updatedTyped covered safe
  have rows := MajorWindow.lowAt earlier covered updatedTyped
  have atomic : Truncate.AtomicAt (edited h p plan top raised chosen z) updated :=
    WindowPatch.equality (Coded.terminalDefined z) selected (Coded.atomicAt z updated)
  have yes := RowRead.positive source marked degree (.inl valueSmall) domain next
    left right (WindowPatch.terminalDefined (Coded.terminalDefined z)
      h p plan top raised chosen) atomic rows.1 rows.2.1 rows.2.2 signs
  exact ⟨body,env,updated,wf,graph,next,yes⟩

/-- The negative source stays in its own window. Its actual selected
body is false in this same candidate, since every strictly lower row
is already valid at the resulting covered query. -/
theorem First.negativeResponse
    {seed n start bottom i a aliasEnv key degree : M}
    (first : First (edited h p plan top raised chosen z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source h s plan top chosen)
    (below : lt degree first.degree)
    (rank : Degree (atom 4 i a) degree)
    (head : Key.Graph (num 0) aliasEnv (atom 4 i a) key)
    (origin : Windows.Source h s plan top key) :
    ∃ body env value updated,
      mark s (atom 4 i body) env ∧ WF body ∧
      Key.Graph (num 0) env (atom 4 i body) key ∧
      names h value ∧ chart selector i body env value ∧
      lt value bottom ∧ Next env i value updated ∧
      TailForces p s degree body updated False ∧
      ¬ Truncate.Read (edited h p plan top raised chosen z) body updated := by
  obtain ⟨body,env,window,marked,wf,typed,bodyDegree,
    inside,atWindow,point,graph⟩ := Windows.universalSource origin head rank
  have row := source (atom 4 i body) env (.inr marked)
  obtain ⟨value,domain,allowed,updated,next,forced⟩ :=
    (row.2.2.2 i body degree rfl bodyDegree).2 marked
  have degreeInside : le degree n := le_trans (.inl inside) within
  have positive : lt (num 0) degree :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 16)) (universalDegreeLower rank)
  have room : le window (S (add seed window)) :=
    le_trans (le_add_left seed window) (.inl (lt_succ_self _))
  have sourcePoint := lt_of_lt_of_le point room
  have atZero := built.coverBelow positive degreeInside atWindow atBottom
  have limits := atZero.2 i body body env env sourcePoint sourcePoint
    value allowed updated updated next next
  have valueSmall : lt value bottom := lt_of_lt_of_le limits.1 atZero.1
  have covered : ∀ j, lt j degree → ∀ w, Lookup plan j w →
      lt (pair body updated) w := by
    intro j lower w read
    have cover := built.coverBelow lower degreeInside atWindow read
    exact (cover.2 i body body env env sourcePoint sourcePoint
      value allowed updated updated next next).2.1
  have updatedTyped := Assignment.preserves typed domain next.1
  obtain ⟨u,left⟩ := RankSlice.clip p degree
  obtain ⟨v,right⟩ := RankSlice.clip s degree
  have signs := editedSigns (raised := raised) candidate source left right
    (.inl inside) updatedTyped covered safe
  have earlier := fun j (lower : lt j degree) =>
    first.earlier j (lt_trans lower below)
  have rows := MajorWindow.lowAt earlier covered updatedTyped
  have atomic : Truncate.AtomicAt (edited h p plan top raised chosen z) updated :=
    WindowPatch.equality (Coded.terminalDefined z) selected (Coded.atomicAt z updated)
  obtain ⟨bodyRank,bodyRanked⟩ := KeyDegree.total body
  have member : RankSlice.Family degree body :=
    ⟨wf,bodyRank,bodyRanked,KeyDegree.forallBody wf bodyDegree bodyRanked⟩
  have denied : ¬ Truncate.Read (edited h p plan top raised chosen z) body updated := by
    intro yes
    exact (RowRead.readTail
      (WindowPatch.terminalDefined (Coded.terminalDefined z) h p plan top raised chosen)
      left right atomic rows.1 rows.2.1 rows.2.2 signs
      (RankBoolean.base member) forced).mp yes
  exact ⟨body,env,value,updated,marked,wf,graph,domain,allowed,
    valueSmall,next,forced,denied⟩

/-- One actual counter avoids the selector of every universal
anchor whose source point lies in the failed major's window. The
anchor need not be an asserted or even well-formed formula: it is
used only in the fixed, already available selector/update box. -/
theorem First.selectorCounter
    {seed n start bottom i a d key targetKey : M}
    (first : First (edited h p plan top raised chosen z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source h s plan top chosen)
    (wa : WF a) (wd : WF d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (positive : Windows.Source h p plan top key)
    (condition : Truncate.Read (edited h p plan top raised chosen z) a first.env)
    (target : Key.Graph (num 0) first.env (atom 4 i d) targetKey)
    (negative : Windows.Source h s plan top targetKey) :
    ∃ value updated, names h value ∧ lt value bottom ∧
      Next first.env i value updated ∧
      ¬ Truncate.Read (edited h p plan top raised chosen z) d updated ∧
      ∀ anchorBody anchorEnv,
        lt (pair (atom 4 i anchorBody) anchorEnv) first.window →
        ¬ chart selector i anchorBody anchorEnv value := by
  obtain ⟨degree,targetRank⟩ := KeyDegree.total (atom 4 i d)
  have lower := DistRank.targetBelow rank targetRank
  obtain ⟨negativeBody,negativeEnv,value,negativeUpdate,marked,wf,negativeGraph,
    domain,allowed,valueSmall,negativeNext,_,denied⟩ :=
    first.negativeResponse candidate source built within atBottom selected safe
      lower targetRank target negative
  obtain ⟨updated,next⟩ := Choice.nextExists first.env i value
  obtain ⟨bodyKey,targetBodyGraph,negativeBodyGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads wd target negativeGraph next negativeNext
  have falseBody :
      ¬ Truncate.Read (edited h p plan top raised chosen z) d updated := by
    intro yes
    exact denied ((Truncate.readAt negativeBodyGraph).mpr
      ((Truncate.readAt targetBodyGraph).mp yes))
  have outside : ∀ anchorBody anchorEnv,
      lt (pair (atom 4 i anchorBody) anchorEnv) first.window →
      ¬ chart selector i anchorBody anchorEnv value := by
    intro anchorBody anchorEnv point available
    obtain ⟨body,env,sourceUpdate,formed,sourceGraph,sourceNext,yes⟩ :=
      sourceAtSelector candidate source built within atBottom large selected safe
        first.earlier first.atWindow positive head rank point domain available
    obtain ⟨released,sourceBodyGraph,majorBodyGraph⟩ :=
      _root_.LTF.RULES.RankTail.releaseHeads formed sourceGraph head sourceNext next
    have implication : Truncate.Read (edited h p plan top raised chosen z)
        (atom 3 a d) updated :=
      (Truncate.readAt majorBodyGraph).mpr ((Truncate.readAt sourceBodyGraph).mp yes)
    have conditionAtUpdate :=
      (Truncate.fresh wa fresh next.1).mp condition
    exact falseBody ((Truncate.implication
      (WindowPatch.terminalDefined (Coded.terminalDefined z) h p plan top raised chosen)
      a d updated).mp implication conditionAtUpdate)
  exact ⟨value,updated,domain,valueSmall,next,falseBody,outside⟩

/-- In particular the counter is not permitted at the displayed
target and is not any register value in that assignment. The
statement does not exclude another, independently certified counter. -/
theorem First.escapingCounter
    {seed n start bottom i a d key targetKey : M}
    (first : First (edited h p plan top raised chosen z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source h s plan top chosen)
    (wa : WF a) (wd : WF d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (positive : Windows.Source h p plan top key)
    (condition : Truncate.Read (edited h p plan top raised chosen z) a first.env)
    (target : Key.Graph (num 0) first.env (atom 4 i d) targetKey)
    (negative : Windows.Source h s plan top targetKey) :
    ∃ value updated, names h value ∧ lt value bottom ∧
      Next first.env i value updated ∧
      ¬ Truncate.Read (edited h p plan top raised chosen z) d updated ∧
      ¬ chart selector i d first.env value ∧
      ∀ name, ¬ Lookup first.env name value := by
  obtain ⟨value,updated,domain,valueSmall,next,falseBody,outside⟩ :=
    first.selectorCounter candidate source built within atBottom large selected safe
      wa wd fresh rank rowPoint head positive condition target negative
  have smaller : lt (atom 4 i d) (DistGeneral.code i a d) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 i d))
      (Choice.rightSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d)))
  have point := MultiArchiveMax.pointSmall (.inl smaller) rowPoint
  have excluded := outside d first.env point
  exact ⟨value,updated,domain,valueSmall,next,falseBody,excluded,
    fun name lookup => excluded (Tower.available i d first.env name value lookup)⟩

#print axioms sourceAtSelector
#print axioms First.negativeResponse
#print axioms First.selectorCounter
#print axioms First.escapingCounter
end LTF.RULES.RankTail.LocalObstruction.Window
