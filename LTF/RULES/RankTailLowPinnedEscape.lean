import LTF.RULES.RankTailLowPinnedDistribution
import LTF.RULES.RankTailLowPinnedExit
import LTF.RULES.RankTailMarkedDist

/-! An actual counter in the new low-pinned reading is tested
against the displayed target's own selector. If selected, the same
source row and lower windows force its body true at that very value.
The remaining witness is therefore a genuine escaping value, not
a merely false universal or an inferred negative source. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z b q window key : M}

/-- A selected value may be anchored at the displayed consequent
body; it need not be selected at the larger positive major body. -/
theorem Candidate.sourceAtSelector
    {seed n start bottom i a anchor aliasEnv key value : M}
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
    (small : lt (pair (atom 4 i anchor) aliasEnv) window)
    (domain : names h value)
    (allowed : chart selector i anchor aliasEnv value) :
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
  obtain ⟨updated,next⟩ := Choice.nextExists env i value
  obtain ⟨aliasUpdated,aliasNext⟩ := Choice.nextExists aliasEnv i value
  have atZero := built.coverBelow positive qInside atWindow atBottom
  have limit := atZero.2 i body anchor env aliasEnv sourcePoint aliasPoint
    value allowed updated aliasUpdated next aliasNext
  have valueSmall : lt value b :=
    lt_of_lt_of_le limit.1 (le_trans atZero.1 large)
  have covered : ∀ j, lt j q → ∀ window, Lookup plan j window →
      lt (pair body updated) window := by
    intro j lower win read
    have cover := built.coverBelow lower qInside atWindow read
    exact (cover.2 i body anchor env aliasEnv sourcePoint aliasPoint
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

/-- A selected consequent value forces the actual parent body
at that same value and contradicts the supplied counter. -/
theorem Candidate.counterEscapes
    {seed n start bottom i a d env value updated : M}
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b)
    (earlier : ∀ j, lt j q → MajorWindow.Valid (Terminal z) h plan j)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) env (atom 4 i (atom 3 a d)) key)
    (rank : Degree (atom 4 i (atom 3 a d)) q)
    (targetSmall : lt (pair (atom 4 i d) env) window)
    (formed : WF a) (fresh : Absent i a) (condition : Truncate.Read (Terminal z) a env)
    (domain : names h value) (next : Next env i value updated)
    (denied : ¬ Truncate.Read (Terminal z) d updated) :
    ¬ chart selector i d env value ∧ ∀ name, ¬ Lookup env name value := by
  have escaped : ¬ chart selector i d env value := by
    intro allowed
    obtain ⟨body,sourceEnv,sourceUpdated,wf,sourceGraph,sourceNext,yes⟩ :=
      candidate.sourceAtSelector source built within atBottom large earlier
        atWindow origin head rank targetSmall domain allowed
    obtain ⟨bodyKey,sourceBody,displayedBody⟩ :=
      _root_.LTF.RULES.RankTail.releaseHeads wf sourceGraph head sourceNext next
    have major : Truncate.Read (Terminal z) (atom 3 a d) updated :=
      (Truncate.readAt displayedBody).mpr ((Truncate.readAt sourceBody).mp yes)
    have guard : Truncate.Read (Terminal z) a updated :=
      (Truncate.fresh formed fresh next.1).mp condition
    exact denied ((Truncate.implication (terminalDefined z) a d updated).mp major guard)
  exact ⟨escaped,fun name lookup => escaped (Tower.available i d env name value lookup)⟩

#print axioms Candidate.sourceAtSelector
#print axioms Candidate.counterEscapes
end LTF.RULES.RankTail.Coded

namespace LTF.RULES.RankTail.LowPinned
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound floor initial oldZ z chosen selectedRoot selectedEnv b : M}
variable {seed n start bottom rows nodes points : M}

/-- Produce the concrete positive-source distribution and an
actual counter in one reading, including mixed targets above the
original raise. The selector escape remains an explicit boundary. -/
theorem Best.sourceEscape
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
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points) :
    ∃ i a d env window key value updated,
      Lookup plan first.degree window ∧
      lt (pair (DistGeneral.code i a d) env) window ∧
      Assignment.Admissible (names h) env ∧ WF a ∧ WF d ∧ Absent i a ∧
      Degree (atom 4 i (atom 3 a d)) first.degree ∧
      Key.Graph (num 0) env (atom 4 i (atom 3 a d)) key ∧
      Windows.Source h p plan top key ∧
      Truncate.Read (Coded.Terminal z) a env ∧
      ¬ Truncate.Read (Coded.Terminal z) (atom 4 i d) env ∧
      lt value (prefixWitnessLimit nodes) ∧ names h value ∧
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
    counter best original matching selectedWF selectedRank selectedGraph
      first source built within atBottom keys catalog budget wd targetRank lower
      targetGraph (lt_of_lt_of_le targetPoint room) denied
  have escaped := best.member.counterEscapes source built within atBottom large
    first.earlier atWindow positive head rank targetPoint wa fresh condition domain next no
  exact ⟨i,a,d,env,window,key,value,updated,atWindow,point,typed,wa,wd,fresh,
    rank,head,positive,condition,denied,valueSmall,domain,next,no,escaped.1,escaped.2⟩

#print axioms Best.sourceEscape
end LTF.RULES.RankTail.LowPinned
