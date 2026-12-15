import LTF.RULES.RankTailWindowObstruction
import LTF.RULES.RankTailFalseAlternative

/-! Actual source responses in any coded candidate that satisfies
the strictly earlier degree windows. The current code is retained
through every update, its real source signs supply the exact slices,
and its actual atoms supply the checked local table. This consumes
positive-source counterrequests without restricting the candidate
to a particular patch shape. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z b q window key : M}

theorem Candidate.sourceAtLookup
    {seed n start bottom i a aliasEnv key name value : M}
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b)
    (earlier : ∀ j, lt j q →
      MajorWindow.Valid (Terminal z) h plan j)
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
      Truncate.Read (Terminal z) body updated := by
  have positive : lt (num 0) q :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 16))
      (universalDegreeLower rank)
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
  have signs := candidate.sliceSigns source left right (.inl below)
    updatedTyped covered
  have rows := MajorWindow.lowAt earlier covered updatedTyped
  have yes := RowRead.positive source marked degree (.inl valueSmall) domain next
    left right (terminalDefined z) (atomicAt z updated)
      rows.1 rows.2.1 rows.2.2 signs
  exact ⟨body,env,updated,wf,graph,next,yes⟩

theorem Candidate.sourceInstance
    {seed n start bottom i y a d aliasEnv key : M}
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (earlier : ∀ j, lt j q →
      MajorWindow.Valid (Terminal z) h plan j)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) aliasEnv (atom 4 i a) key)
    (rank : Degree (atom 4 i a) q)
    (typed : Assignment.Admissible (names h) aliasEnv)
    (small : lt (pair (atom 4 i a) aliasEnv) window)
    (wf : WF a) (safe : Safe i y a) (sub : Subst i y a d) :
    Truncate.Read (Terminal z) d aliasEnv := by
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv y
  obtain ⟨body,env,updated,formed,graph,next,yes⟩ :=
    candidate.sourceAtLookup source built within atBottom large
      earlier atWindow origin head rank typed small lookup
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

theorem Candidate.sourceSelf
    {seed n start bottom i a aliasEnv key : M}
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (earlier : ∀ j, lt j q →
      MajorWindow.Valid (Terminal z) h plan j)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) aliasEnv (atom 4 i a) key)
    (rank : Degree (atom 4 i a) q)
    (typed : Assignment.Admissible (names h) aliasEnv)
    (small : lt (pair (atom 4 i a) aliasEnv) window) :
    Truncate.Read (Terminal z) a aliasEnv := by
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv i
  obtain ⟨body,env,updated,wf,graph,next,yes⟩ :=
    candidate.sourceAtLookup source built within atBottom large
      earlier atWindow origin head rank typed small lookup
  obtain ⟨bodyKey,bodyGraph,targetGraph⟩ := releaseSelf wf graph head lookup next
  exact (Truncate.readAt targetGraph).mpr ((Truncate.readAt bodyGraph).mp yes)


private theorem representedRank {c e : M}
    (represented : UniversalAt q key)
    (graph : Key.Graph (num 0) e c key) : Degree c q := by
  obtain ⟨_,root,rootEnv,wf,origin,degree⟩ := represented
  obtain ⟨r,read⟩ := KeyDegree.total c
  have equal : q = r := Key.measureCoincide wf origin graph degree read
  exact equal.symm ▸ read

/-- A real positive-source counterrequest at a first failed degree
cannot be an instantiation or self request. Its remaining distribution
keeps the actual alias point, source key, and current coded reading. -/
theorem Candidate.badTailDistribution
    {seed n start bottom : M}
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (earlier : ∀ j, lt j q →
      MajorWindow.Valid (Terminal z) h plan j)
    (represented : UniversalAt q key)
    (origin : Windows.Source h p plan top key)
    (bad : BadTail (Terminal z) h plan q key) :
    ∃ i a d env window, Lookup plan q window ∧
      lt (pair (DistGeneral.code i a d) env) window ∧
      Assignment.Admissible (names h) env ∧
      WF a ∧ WF d ∧ Absent i a ∧
      Degree (atom 4 i (atom 3 a d)) q ∧
      Key.Graph (num 0) env (atom 4 i (atom 3 a d)) key ∧
      Truncate.Read (Terminal z) (atom 4 i (atom 3 a d)) env ∧
      Truncate.Read (Terminal z) a env ∧
      ¬ Truncate.Read (Terminal z) (atom 4 i d) env := by
  rcases bad with ⟨i,y,a,d,env,window,atWindow,point,typed,wf,safe,sub,head,no⟩ |
    ⟨i,a,d,env,window,atWindow,point,typed,wa,wd,fresh,head,condition,no⟩ |
    ⟨i,a,env,window,atWindow,point,typed,wf,head,no⟩
  · have rank := representedRank represented head
    have headPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.leftSmall 3 (atom 4 i a) d)) point
    exact (no (candidate.sourceInstance source built within atBottom large
      earlier atWindow origin head rank typed headPoint wf safe sub)).elim
  · have rank := representedRank represented head
    have yes := candidate.sourcePositive
      ⟨i,atom 3 a d,.inr (.inr rfl)⟩ head origin
    exact ⟨i,a,d,env,window,atWindow,point,typed,wa,wd,fresh,
      rank,head,yes,condition,no⟩
  · have rank := representedRank represented head
    exact (no (candidate.sourceSelf source built within atBottom large
      earlier atWindow origin head rank typed point)).elim

#print axioms Candidate.sourceAtLookup
#print axioms Candidate.sourceInstance
#print axioms Candidate.sourceSelf
#print axioms Candidate.badTailDistribution
end LTF.RULES.RankTail.Coded
