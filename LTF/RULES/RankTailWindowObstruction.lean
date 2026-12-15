import LTF.RULES.RankTailLocalObstruction
import LTF.RULES.RankTailMajorWindow
import LTF.RULES.RankTailWindowCounter
import LTF.RULES.RankTailCodedCandidate
import LTF.RULES.MultiArchiveMax

/-! Least failure ranges over fixed rank windows. Later source-body
queries use the original Cover, rather than transported leastness
at a different assignment. At the least failed degree, retained
positive sources answer instantiation and self. Distribution remains
a genuine conditional obstruction without an invented negative mark. -/
namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s plan top bound z raised chosen b q r c e window : M}

theorem invalidAt (predicate : Definable P)
    (fault : LogicalFault P e (S c) q)
    (typed : Assignment.Admissible (names h) e)
    (atWindow : Lookup plan q window) (point : lt (pair c e) window) :
    ¬ MajorWindow.Valid P h plan q := by
  intro valid
  have row (code : M) (small : lt code (S c)) :=
    valid code e window atWindow
      (MultiArchiveMax.pointSmall (lt_succ.mp small) point) typed
  rcases fault with ⟨x,y,a,d,small,wf,safe,sub,rank,yes,no⟩ |
    ⟨i,a,b,small,wa,wb,fresh,rank,yes,condition,no⟩ |
    ⟨i,a,small,wf,rank,yes,no⟩
  · exact no ((Truncate.implication predicate (atom 4 x a) d e).mp
      ((row _ small).1 x y a d rfl wf safe sub rank) yes)
  · exact no ((Truncate.implication predicate a (atom 4 i b) e).mp
      ((Truncate.implication predicate (atom 4 i (atom 3 a b))
        (atom 3 a (atom 4 i b)) e).mp
        ((row _ small).2.1 i a b rfl wa wb fresh rank) yes) condition)
  · exact no ((row _ small).2.2 i a rfl wf rank yes)

/-- Recover a raw failure; self retains its shorter head cutoff. -/
theorem failedRow (predicate : Definable P)
    (failed : ¬ MajorWindow.Valid P h plan q) :
    ∃ c e window, Lookup plan q window ∧ lt (pair c e) window ∧
      Assignment.Admissible (names h) e ∧ LogicalFault P e (S c) q := by
  apply Classical.byContradiction
  intro absent
  apply failed
  intro code env win lookup small typed
  refine ⟨?_,?_,?_⟩
  · intro x y a d equal wf safe sub rank
    subst code
    apply (Truncate.implication predicate (atom 4 x a) d env).mpr
    intro yes
    apply Classical.byContradiction
    intro no
    exact absent ⟨KeyTruth.instCode x a d,env,win,lookup,small,typed,
      .inl ⟨x,y,a,d,lt_succ_self _,wf,safe,sub,rank,yes,no⟩⟩
  · intro i a b equal wa wb fresh rank
    subst code
    apply (Truncate.implication predicate
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mpr
    intro yes
    apply (Truncate.implication predicate a (atom 4 i b) env).mpr
    intro condition
    apply Classical.byContradiction
    intro no
    exact absent ⟨DistGeneral.code i a b,env,win,lookup,small,typed,
      .inr (.inl ⟨i,a,b,lt_succ_self _,wa,wb,fresh,rank,yes,condition,no⟩)⟩
  · intro i a equal wf rank yes
    subst code
    apply Classical.byContradiction
    intro no
    exact absent ⟨atom 4 i a,env,win,lookup,small,typed,
      .inr (.inr ⟨i,a,lt_succ_self _,wf,rank,yes,no⟩)⟩

structure First (P : M → Prop) (h plan top : M) where
  degree : M
  code : M
  env : M
  window : M
  below : lt degree top
  atWindow : Lookup plan degree window
  point : lt (pair code env) window
  admitted : Assignment.Admissible (names h) env
  failed : LogicalFault P env (S code) degree
  earlier : ∀ j, lt j degree → MajorWindow.Valid P h plan j

/-- Reuse the PA-definable least window predicate, including all its
assignments, instead of taking a new least at each update. -/
theorem select (predicate : Definable P)
    (inside : lt q top) (bad : ¬ MajorWindow.Valid P h plan q) :
    Nonempty (First P h plan top) := by
  obtain ⟨degree,below,failed,earlier⟩ :=
    MajorWindow.firstFailure predicate inside bad
  obtain ⟨code,env,window,lookup,point,admitted,fault⟩ :=
    failedRow predicate failed
  exact ⟨⟨degree,code,env,window,below,lookup,point,admitted,fault,earlier⟩⟩

theorem selectLocal (predicate : Definable P)
    (inside : lt q top) (fault : LogicalFault P e (S c) q)
    (typed : Assignment.Admissible (names h) e)
    (atWindow : Lookup plan q window) (point : lt (pair c e) window) :
    Nonempty (First P h plan top) :=
  select predicate inside (invalidAt predicate fault typed atWindow point)

theorem First.lowAt (first : First P h plan top)
    (inside : le r first.degree)
    (covered : ∀ j, lt j r → ∀ window, Lookup plan j window →
      lt (pair c e) window)
    (typed : Assignment.Admissible (names h) e) :
    Truncate.LowInstances P e r (S c) ∧
      Truncate.LowDistribution P e r (S c) ∧
      Truncate.LowSelf P e r (S c) :=
  MajorWindow.lowAtBelow first.earlier inside covered typed

abbrev edited (h p plan top raised chosen z : M) :=
  WindowPatch.Terminal (Coded.Terminal z) h p plan top raised chosen

/-- Literal candidate signs suffice for the actual strict slice.
No new lower logical validity is presumed in this step. -/
theorem editedSigns {u v body : M}
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (left : RankSlice.Slice p q u) (right : RankSlice.Slice s q v)
    (inside : le q top) (typed : Assignment.Admissible (names h) e)
    (covered : ∀ j, lt j q → ∀ window, Lookup plan j window →
      lt (pair body e) window)
    (safe : ¬ Windows.Source h s plan top chosen) :
    RowRead.Signs (edited h p plan top raised chosen z) u v e (S body) := by
  have before := candidate.sliceSigns source left right inside typed covered
  intro c small
  constructor
  · intro hit
    exact WindowPatch.slicePositiveKept (Coded.terminalDefined z) source
      left inside hit typed small covered ((before c small).1 hit)
  · intro hit yes
    have same := WindowPatch.negativeGain (Coded.terminalDefined z)
      (source.leaf (.inr (right.forget hit))) ((before c small).2 hit) yes
    exact safe (Windows.sliceSource right inside hit typed small covered same)

/-- The actual positive source answers one lookup value. Cover puts
its one actual update in every strict lower query window; the plan's
zeroth window bounds the challenge before this Mask is selected. -/
theorem sourceAtLookup
    {seed n start bottom i a aliasEnv key name value : M}
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source h s plan top chosen)
    (earlier : ∀ j, lt j q →
      MajorWindow.Valid (edited h p plan top raised chosen z) h plan j)
    (positive : lt (num 0) q)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) aliasEnv (atom 4 i a) key)
    (rank : Degree (atom 4 i a) q)
    (typed : Assignment.Admissible (names h) aliasEnv)
    (small : lt (pair (atom 4 i a) aliasEnv) window)
    (lookup : Lookup aliasEnv name value) :
    ∃ body env updated, WF body ∧
      Key.Graph (num 0) env (atom 4 i body) key ∧
      Next env i value updated ∧
      Truncate.Read (edited h p plan top raised chosen z) body updated := by
  obtain ⟨body,env,actualWindow,marked,wf,admitted,degree,
    below,actualAt,point,graph⟩ := Windows.universalSource origin head rank
  have same : actualWindow = window := Diagonal.unique actualAt atWindow
  subst actualWindow
  have qInside : le q n := le_trans (.inl below) within
  have room : le window (S (add seed window)) :=
    le_trans (le_add_left seed window) (.inl (lt_succ_self (add seed window)))
  have sourcePoint := lt_of_lt_of_le point room
  have aliasPoint := lt_of_lt_of_le small room
  have domain : names h value := typed name value lookup
  have allowed := Tower.available i a aliasEnv name value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists env i value
  obtain ⟨aliasUpdated,aliasNext⟩ := Choice.nextExists aliasEnv i value
  have atZero := built.coverBelow positive qInside atWindow atBottom
  have limit := atZero.2 i body a env aliasEnv sourcePoint aliasPoint
    value allowed updated aliasUpdated next aliasNext
  have valueSmall : lt value b :=
    lt_of_lt_of_le limit.1 (le_trans atZero.1 large)
  have covered : ∀ j, lt j q → ∀ window, Lookup plan j window →
      lt (pair body updated) window := by
    intro j lower win read
    have cover := built.coverBelow lower qInside atWindow read
    exact (cover.2 i body a env aliasEnv sourcePoint aliasPoint
      value allowed updated aliasUpdated next aliasNext).2.1
  have updatedTyped := Assignment.preserves admitted domain next.1
  obtain ⟨u,left⟩ := RankSlice.clip p q
  obtain ⟨v,right⟩ := RankSlice.clip s q
  have signs := editedSigns (raised := raised) candidate source left right (.inl below)
    updatedTyped covered safe
  have rows := MajorWindow.lowAt earlier covered updatedTyped
  have atomic : Truncate.AtomicAt
      (edited h p plan top raised chosen z) updated :=
    WindowPatch.equality (Coded.terminalDefined z) selected (Coded.atomicAt z updated)
  have yes := RowRead.positive source marked degree (.inl valueSmall) domain next
    left right (WindowPatch.terminalDefined (Coded.terminalDefined z)
      h p plan top raised chosen) atomic rows.1 rows.2.1 rows.2.2 signs
  exact ⟨body,env,updated,wf,graph,next,yes⟩

theorem sourceInstance
    {seed n start bottom i y a d aliasEnv key : M}
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safeKey : ¬ Windows.Source h s plan top chosen)
    (earlier : ∀ j, lt j q →
      MajorWindow.Valid (edited h p plan top raised chosen z) h plan j)
    (positive : lt (num 0) q)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) aliasEnv (atom 4 i a) key)
    (rank : Degree (atom 4 i a) q)
    (typed : Assignment.Admissible (names h) aliasEnv)
    (small : lt (pair (atom 4 i a) aliasEnv) window)
    (wf : WF a) (safe : Safe i y a) (sub : Subst i y a d) :
    Truncate.Read (edited h p plan top raised chosen z) d aliasEnv := by
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv y
  obtain ⟨body,env,updated,formed,graph,next,yes⟩ :=
    sourceAtLookup candidate source built within atBottom large selected safeKey
      earlier positive atWindow origin head rank typed small lookup
  obtain ⟨bodyKey,bodyGraph,targetGraph⟩ :=
    Patch.instantiateAlias formed wf graph head safe sub lookup next
  exact (Truncate.readAt targetGraph).mpr ((Truncate.readAt bodyGraph).mp yes)

private theorem releaseSelf {i body a env aliasEnv updated key value : M}
    (wf : WF body)
    (source : Key.Graph (num 0) env (atom 4 i body) key)
    (aliasGraph : Key.Graph (num 0) aliasEnv (atom 4 i a) key)
    (lookup : Lookup aliasEnv i value) (next : Next env i value updated) :
    ∃ bodyKey, Key.Graph (num 0) updated body bodyKey ∧
      Key.Graph (num 0) aliasEnv a bodyKey := by
  obtain ⟨scope,bodyKey,rfl,adds,sourceBody⟩ := source.all
  obtain ⟨other,otherScope,same,otherAdds,aliasBody⟩ := aliasGraph.outputAll
  have equal : a = other := (pair_inj (pair_inj (pair_inj same).2).2).1
  subst other
  have aligned := aliasBody.changeScope
    (fun j => (otherAdds j).trans (adds j).symm)
  have unchanged : Assignment.Change aliasEnv i value aliasEnv :=
    ⟨lookup,fun _ _ _ hit => hit⟩
  obtain ⟨left,leftGraph⟩ := Key.total updated body (num 0)
  obtain ⟨right,rightGraph⟩ := Key.total aliasEnv a (num 0)
  have equal := Key.release wf adds next.1 unchanged sourceBody aligned leftGraph rightGraph
  exact ⟨left,leftGraph,equal.symm ▸ rightGraph⟩

theorem sourceSelf
    {seed n start bottom i a aliasEnv key : M}
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source h s plan top chosen)
    (earlier : ∀ j, lt j q →
      MajorWindow.Valid (edited h p plan top raised chosen z) h plan j)
    (positive : lt (num 0) q)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) aliasEnv (atom 4 i a) key)
    (rank : Degree (atom 4 i a) q)
    (typed : Assignment.Admissible (names h) aliasEnv)
    (small : lt (pair (atom 4 i a) aliasEnv) window) :
    Truncate.Read (edited h p plan top raised chosen z) a aliasEnv := by
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv i
  obtain ⟨body,env,updated,wf,graph,next,yes⟩ :=
    sourceAtLookup candidate source built within atBottom large selected safe
      earlier positive atWindow origin head rank typed small lookup
  obtain ⟨bodyKey,bodyGraph,targetGraph⟩ := releaseSelf wf graph head lookup next
  exact (Truncate.readAt targetGraph).mpr ((Truncate.readAt bodyGraph).mp yes)

/-- Above the raised class, a true universal must name an actual
positive source in that exact degree window. -/
theorem sourceOfHead {i a key root rootEnv : M}
    (rootWF : WF root) (rootRank : Degree root raised)
    (rootGraph : Key.Graph (num 0) rootEnv root chosen)
    (wf : WF a) (head : Key.Graph (num 0) e (atom 4 i a) key)
    (rank : Degree (atom 4 i a) q) (higher : lt raised q)
    (yes : Truncate.Read (edited h p plan top raised chosen z) (atom 4 i a) e) :
    Windows.Source h p plan top key := by
  rcases (WindowPatch.head (Coded.terminalDefined z) wf head rank).mp yes with
    ⟨_,low | origin⟩ | equal
  · exact (not_lt_of_le low higher).elim
  · exact origin
  · have same := Key.measureCoincide rootWF rootGraph (equal ▸ head) rootRank rank
    exact (lt_irrefl raised (same.symm ▸ higher)).elim

/-- At the least failed degree above the raised key, both direct
cases are discharged by actual source responses. The remaining row
is a genuine distribution with a retained positive major. -/
theorem First.distribution
    {seed n start bottom root rootEnv : M}
    (first : First (edited h p plan top raised chosen z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safeKey : ¬ Windows.Source h s plan top chosen)
    (rootWF : WF root) (rootRank : Degree root raised)
    (rootGraph : Key.Graph (num 0) rootEnv root chosen)
    (higher : lt raised first.degree) :
    ∃ i a d key, WF a ∧ WF d ∧ Absent i a ∧
      Degree (atom 4 i (atom 3 a d)) first.degree ∧
      lt (pair (DistGeneral.code i a d) first.env) first.window ∧
      Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key ∧
      Windows.Source h p plan top key ∧
      Truncate.Read (edited h p plan top raised chosen z)
        (atom 4 i (atom 3 a d)) first.env ∧
      Truncate.Read (edited h p plan top raised chosen z) a first.env ∧
      ¬ Truncate.Read (edited h p plan top raised chosen z)
        (atom 4 i d) first.env := by
  have positive : lt (num 0) first.degree :=
    lt_of_le_of_lt (zero_le raised) higher
  rcases first.failed with ⟨i,y,a,d,small,wf,safe,sub,rank,yes,no⟩ |
    ⟨i,a,d,small,wa,wd,fresh,rank,yes,condition,no⟩ |
    ⟨i,a,small,wf,rank,yes,no⟩
  · obtain ⟨key,head⟩ := Key.total first.env (atom 4 i a) (num 0)
    have origin := sourceOfHead rootWF rootRank rootGraph wf head rank higher yes
    have rowPoint := MultiArchiveMax.pointSmall (lt_succ.mp small) first.point
    have headPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.leftSmall 3 (atom 4 i a) d)) rowPoint
    exact (no (sourceInstance candidate source built within atBottom large selected safeKey
      first.earlier positive first.atWindow origin head rank first.admitted
      headPoint wf safe sub)).elim
  · obtain ⟨key,head⟩ :=
      Key.total first.env (atom 4 i (atom 3 a d)) (num 0)
    have origin := sourceOfHead rootWF rootRank rootGraph
      (RawTree.wfImpIntro wa wd) head rank higher yes
    exact ⟨i,a,d,key,wa,wd,fresh,rank,
      MultiArchiveMax.pointSmall (lt_succ.mp small) first.point,
      head,origin,yes,condition,no⟩
  · obtain ⟨key,head⟩ := Key.total first.env (atom 4 i a) (num 0)
    have origin := sourceOfHead rootWF rootRank rootGraph wf head rank higher yes
    have headPoint := MultiArchiveMax.pointSmall (lt_succ.mp small) first.point
    exact (no (sourceSelf candidate source built within atBottom large selected safeKey
      first.earlier positive first.atWindow origin head rank first.admitted headPoint)).elim

#print axioms selectLocal
#print axioms editedSigns
#print axioms sourceAtLookup
#print axioms sourceInstance
#print axioms sourceSelf
#print axioms First.distribution
end LTF.RULES.RankTail.LocalObstruction.Window
