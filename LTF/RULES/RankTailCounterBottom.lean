import LTF.RULES.RankTailLowPinnedExit
import LTF.RULES.RankTailLowPinnedEscape

/-! Each actual endpoint uses its own positive-degree window.
Cover bounds its one value by bottom; distribution keeps that value. -/
namespace LTF.RULES.RankTail.FiniteExit
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z challenge seed n start bottom : M}
variable {i body originEnv key q window value : M}

private theorem windowValueBelow {a env : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (rank : Degree (atom 4 i a) q) (lower : lt q top)
    (atWindow : Lookup plan q window)
    (point : lt (pair (atom 4 i a) env) window)
    (allowed : chart selector i a env value) : lt value bottom := by
  have positive : lt (num 0) q :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 16))
      (universalDegreeLower rank)
  have qInside : le q n := le_trans (.inl lower) within
  have room : le window (S (add seed window)) :=
    le_trans (le_add_left seed window) (.inl (lt_succ_self _))
  have actual := lt_of_lt_of_le point room
  obtain ⟨updated,next⟩ := Choice.nextExists env i value
  have cover := built.coverBelow positive qInside atWindow atBottom
  exact lt_of_lt_of_le
    (cover.2 i a a env env actual actual value allowed updated updated next next).1
    cover.1

theorem negativeBelowBottom
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (formed : WF body) (rank : Degree (atom 4 i body) q)
    (earlier : ∀ j, lt j q → MajorWindow.Valid (Coded.Terminal z) h plan j)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (negative : Windows.Source h s plan top key) :
    FiniteTests.Counter (Coded.Terminal z) h bottom i originEnv body := by
  obtain ⟨otherBody,otherEnv,window,marked,wf,typed,otherRank,
    inside,atWindow,point,otherGraph⟩ :=
    Windows.universalSource negative origin rank
  obtain ⟨value,domain,allowed,otherUpdate,otherNext,forced⟩ :=
    ((source (atom 4 i otherBody) otherEnv (.inr marked)).2.2.2
      i otherBody q rfl otherRank).2 marked
  have valueSmall := windowValueBelow built within atBottom
    otherRank inside atWindow point allowed
  have qInside : le q n := le_trans (.inl inside) within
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
  have rows := MajorWindow.lowAt earlier covered updatedTyped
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

private theorem selfBodyKey {a env updated value : M}
    (formed : WF body)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (aliasGraph : Key.Graph (num 0) env (atom 4 i a) key)
    (lookup : Lookup env i value) (next : Next originEnv i value updated) :
    ∃ bodyKey, Key.Graph (num 0) updated body bodyKey ∧
      Key.Graph (num 0) env a bodyKey := by
  obtain ⟨scope,bodyKey,rfl,adds,sourceBody⟩ := origin.all
  obtain ⟨other,otherScope,same,otherAdds,aliasBody⟩ := aliasGraph.outputAll
  have equal : a = other := (pair_inj (pair_inj (pair_inj same).2).2).1
  subst other
  have aligned := aliasBody.changeScope
    (fun j => (otherAdds j).trans (adds j).symm)
  have unchanged : Assignment.Change env i value env :=
    ⟨lookup,fun _ _ _ hit => hit⟩
  obtain ⟨left,leftGraph⟩ := Key.total updated body (num 0)
  obtain ⟨right,rightGraph⟩ := Key.total env a (num 0)
  have equal := Key.release formed adds next.1 unchanged sourceBody aligned leftGraph rightGraph
  exact ⟨left,leftGraph,equal.symm ▸ rightGraph⟩

theorem counterOracleBottom {ceiling : M}
    (alternative : ∀ root env key r, WF root → Degree root r →
      Key.Graph (num 0) env root key → Truncate.Universal key →
      lt r top → lt key bound → ¬ Coded.Terminal z key →
      Windows.Source h s plan top key ∨
        Coded.BadTail (Coded.Terminal z) h plan r key)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (earlier : ∀ j, lt j ceiling → MajorWindow.Valid (Coded.Terminal z) h plan j)
    (formed : WF body) (rank : Degree (atom 4 i body) q)
    (lower : lt q top) (rankRoom : le q ceiling)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Truncate.Read (Coded.Terminal z) (atom 4 i body) originEnv) :
    FiniteTests.Counter (Coded.Terminal z) h bottom i originEnv body := by
  let R := fun body => ∀ r key, WF body →
    Degree (atom 4 i body) r → lt r top → le r ceiling →
    Key.Graph (num 0) originEnv (atom 4 i body) key →
    lt (pair (atom 4 i body) originEnv) bottom →
    ¬ Coded.Terminal z key →
    FiniteTests.Counter (Coded.Terminal z) h bottom i originEnv body
  have predicate := Coded.terminalDefined z
  have defined : Definable R := by
    unfold Definable R atom le
    repeat' first
      | apply app₁ (FiniteTests.counterDefined predicate h bottom i originEnv)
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
  have no : ¬ Coded.Terminal z key :=
    fun yes => denied ((Coded.readLeaf
      (z := z) ⟨i,body,.inr (.inr rfl)⟩ origin).mpr yes)
  suffices R body from this q key formed rank lower rankRoom origin point no
  apply strong_induction_on body defined
  intro body ih r key formed rank lower rankRoom origin point denied
  have lowRows : ∀ j, lt j r → MajorWindow.Valid (Coded.Terminal z) h plan j :=
    fun j small => earlier j (lt_of_lt_of_le small rankRoom)
  rcases alternative (atom 4 i body) originEnv key r
      (RawTree.wfAllIntro i formed) rank origin
      (Truncate.universalKey origin) lower (keys _ _ _ point origin) denied
      with negative | bad
  · exact negativeBelowBottom candidate source built within atBottom
      formed rank lowRows origin negative
  have sameRank {code env : M} (graph : Key.Graph (num 0) env code key) :
      Degree code r := by
    obtain ⟨degree,actual⟩ := KeyDegree.total code
    have equal := Key.measureCoincide (RawTree.wfAllIntro i formed)
      origin graph rank actual
    exact equal.symm ▸ actual
  rcases bad with ⟨j,name,a,d,env,window,lookup,small,typed,wf,safe,sub,graph,no⟩ |
    ⟨j,a,b,env,window,lookup,small,typed,wa,wb,fresh,graph,condition,no⟩ |
    ⟨j,a,env,window,lookup,small,typed,wf,graph,no⟩
  · have binders := Patch.sameBinder origin graph
    subst j
    have headPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.leftSmall 3 (atom 4 i a) d)) small
    obtain ⟨value,read⟩ := Diagonal.existsLookup env name
    have valueSmall := windowValueBelow built within atBottom
      (sameRank graph) lower lookup headPoint (Tower.available i a env name value read)
    obtain ⟨updated,next⟩ := Choice.nextExists originEnv i value
    obtain ⟨bodyKey,bodyGraph,targetGraph⟩ :=
      Patch.instantiateAlias formed wf origin graph safe sub read next
    exact ⟨value,updated,valueSmall,typed name value read,next,fun yes =>
      no ((Truncate.readAt targetGraph).mpr ((Truncate.readAt bodyGraph).mp yes))⟩
  · have binders := Patch.sameBinder origin graph
    subst j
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
    have originalPoint : lt (pair (atom 4 i child) originEnv) bottom :=
      MultiArchiveMax.pointSmall (.inl (Conditional.headSmall i shorter)) point
    have targetDenied : ¬ Coded.Terminal z targetKey :=
      fun yes => no ((Coded.readLeaf
        (z := z) ⟨i,b,.inr (.inr rfl)⟩ aliasTarget).mpr yes)
    obtain ⟨value,updated,valueSmall,domain,next,falseChild⟩ :=
      ih child shorter targetDegree targetKey children.2 targetRank
        (lt_trans lowerDegree lower)
        (le_trans (.inl lowerDegree) rankRoom)
        rootTarget originalPoint targetDenied
    have identity : Conditional.Responds (Coded.Terminal z) h
        i body originEnv body originEnv := Conditional.reflexive
    have displayed := identity.alias formed origin graph
    have dropped := displayed.drop predicate wa fresh condition
    have response := dropped.alias wb aliasTarget rootTarget
    exact ⟨value,updated,valueSmall,domain,next,fun yes =>
      falseChild (response value updated updated domain next next yes)⟩
  · have binders := Patch.sameBinder origin graph
    subst j
    obtain ⟨value,read⟩ := Diagonal.existsLookup env i
    have valueSmall := windowValueBelow built within atBottom
      (sameRank graph) lower lookup small (Tower.available i a env i value read)
    obtain ⟨updated,next⟩ := Choice.nextExists originEnv i value
    obtain ⟨bodyKey,bodyGraph,targetGraph⟩ := selfBodyKey formed origin graph read next
    exact ⟨value,updated,valueSmall,typed i value read,next,fun yes =>
      no ((Truncate.readAt targetGraph).mpr ((Truncate.readAt bodyGraph).mp yes))⟩

#print axioms negativeBelowBottom
#print axioms counterOracleBottom
end LTF.RULES.RankTail.FiniteExit

namespace LTF.RULES.RankTail.LowPinned
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound floor initial oldZ z chosen selectedRoot selectedEnv : M}
variable {seed n start bottom challenge i body originEnv q key : M}

/-- The same old and new maxima yield an actual value below bottom. -/
theorem counterBottom
    (best : Best h p s plan top bound floor initial z)
    (original : Coded.Best h p s plan top bound oldZ)
    (matching : ∀ key, Coded.Terminal initial key ↔
      WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen key)
    (selectedWF : WF selectedRoot) (selectedRank : Degree selectedRoot floor)
    (selectedGraph : Key.Graph (num 0) selectedEnv selectedRoot chosen)
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (formed : WF body) (rank : Degree (atom 4 i body) q)
    (lower : lt q first.degree)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Patch.Read (Coded.Terminal z) (atom 4 i body) originEnv) :
    FiniteTests.Counter (Coded.Terminal z) h bottom i originEnv body := by
  have alternative : ∀ root env key r, WF root → Degree root r →
      Key.Graph (num 0) env root key → Truncate.Universal key →
      lt r top → lt key bound → ¬ Coded.Terminal z key →
      Windows.Source h s plan top key ∨
        Coded.BadTail (Coded.Terminal z) h plan r key := by
    intro root env key r wf atRank graph universal below small no
    exact best.falseAlternative original matching selectedWF selectedRank selectedGraph
      wf atRank graph universal below small no
  exact FiniteExit.counterOracleBottom alternative best.member source built within
    atBottom keys first.earlier formed rank (lt_trans lower first.below)
    (.inl lower) origin point denied

variable {b : M}

/-- The counter is allowed by the existing Mask challenge.
Its actual body query is not assumed to lie in the higher windows. -/
theorem Best.sourceEscapeBottom
    (best : Best h p s plan top bound floor initial z)
    (original : Coded.Best h p s plan top bound oldZ)
    (matching : ∀ key, Coded.Terminal initial key ↔
      WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen key)
    (selectedWF : WF selectedRoot) (selectedRank : Degree selectedRoot floor)
    (selectedGraph : Key.Graph (num 0) selectedEnv selectedRoot chosen)
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (above : lt floor first.degree)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound) :
    ∃ i a d env window key value updated,
      Lookup plan first.degree window ∧
      lt (pair (DistGeneral.code i a d) env) window ∧
      Assignment.Admissible (names h) env ∧ WF a ∧ WF d ∧ Absent i a ∧
      Degree (atom 4 i (atom 3 a d)) first.degree ∧
      Key.Graph (num 0) env (atom 4 i (atom 3 a d)) key ∧
      Windows.Source h p plan top key ∧
      Truncate.Read (Coded.Terminal z) a env ∧
      ¬ Truncate.Read (Coded.Terminal z) (atom 4 i d) env ∧
      lt value bottom ∧ names h value ∧
      Next env i value updated ∧ ¬ Truncate.Read (Coded.Terminal z) d updated ∧
      ¬ chart selector i d env value ∧ ∀ name, ¬ Lookup env name value := by
  obtain ⟨i,a,d,env,window,key,atWindow,point,typed,wa,wd,fresh,rank,
    head,positive,headTrue,condition,denied⟩ :=
    best.sourceDistribution first above source built within atBottom large
  have tailPoint : lt (pair (atom 3 a (atom 4 i d)) env) window :=
    MultiArchiveMax.pointSmall
      (.inl (Choice.rightSmall 3 (atom 4 i (atom 3 a d))
        (atom 3 a (atom 4 i d)))) point
  have targetPoint : lt (pair (atom 4 i d) env) window :=
    MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 3 a (atom 4 i d))) tailPoint
  have room : le window bottom :=
    built.belowFirst (le_trans (.inl first.below) within) atWindow atBottom
  obtain ⟨targetKey,targetGraph⟩ := Key.total env (atom 4 i d) (num 0)
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i d)
  have lower : lt targetDegree first.degree := DistRank.targetBelow rank targetRank
  obtain ⟨value,updated,valueSmall,domain,next,no⟩ :=
    counterBottom best original matching selectedWF selectedRank selectedGraph
      first source built within atBottom keys wd targetRank lower
      targetGraph (lt_of_lt_of_le targetPoint room) denied
  have escaped := best.member.counterEscapes source built within atBottom large
    first.earlier atWindow positive head rank targetPoint wa fresh condition domain next no
  exact ⟨i,a,d,env,window,key,value,updated,atWindow,point,typed,wa,wd,fresh,
    rank,head,positive,condition,denied,valueSmall,domain,next,no,escaped.1,escaped.2⟩

#print axioms counterBottom
#print axioms Best.sourceEscapeBottom
end LTF.RULES.RankTail.LowPinned
