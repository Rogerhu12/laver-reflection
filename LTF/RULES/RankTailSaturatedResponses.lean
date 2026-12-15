import LTF.RULES.RankTailPositiveDistribution
import LTF.RULES.RankTailActualHead

/-! Available-source saturation gives an actual reverse response
principle for positive quantified bodies. The source family is
constructed first and then kept fixed for every history and every
counter continuation. This does not apply to an arbitrary old
family and does not turn an unselected response counter into a
negative RankTail certificate. -/
namespace LTF.RULES.RankTail.LowerPositive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r records recordCut p s k old c e i a degree : M}

/-- Every available recorded point is true in every genuine stable
history of the same enlarged family which sees that point. -/
theorem Records.availableTrue
    (selected : Records h r recordCut records)
    (included : Free.Includes records (num 0) p s)
    (actual : ∀ cut table, F cut table → AtomicResponses.Family h r p s cut table)
    (stable : ExtendibleTables.Extendible F k old)
    (available : Available h r c e)
    (typed : Assignment.Admissible (names h) e)
    (recorded : lt (pair c e) recordCut) (visible : lt (pair c e) k) :
    mark old c e := by
  have hit : mark records c e := (selected c e).mpr ⟨recorded,available⟩
  obtain ⟨witness,source,marked⟩ := available
  have member := source.closed c e (.inl marked)
  obtain ⟨fresh,good,matching⟩ := stable k (le_refl k)
  obtain ⟨actualP,actualS,u,v,_,keep,left,_,table⟩ := (actual _ _ good).1
  have retained : mark u c e :=
    left.keeps member (keep.1 c e (included.1 c e hit))
  exact (matching (pair c e) visible).mpr
    ((table.asserts typed visible).1 retained)

/-- The reverse direction uses the previously proved actual
response cut for positive syntax, followed by real source
saturation. It is valid at every stable continuation of this same F. -/
theorem Records.responseIff
    (selected : Records h r recordCut records)
    (included : Free.Includes records (num 0) p s)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table → AtomicResponses.Family h r p s cut table)
    (stable : ExtendibleTables.Extendible F k old)
    (member : PositiveForm.Form a) (rank : Degree (atom 4 i a) degree)
    (below : lt degree r) (typed : Assignment.Admissible (names h) e)
    (recorded : lt (pair (atom 4 i a) e) recordCut)
    (visible : lt (pair (atom 4 i a) e) k) :
    mark old (atom 4 i a) e ↔ RelativeResponses.Responds F h k old i a e := by
  constructor
  · exact fun yes => RelativeResponses.Responds.ofTruePrefix
      actual visible yes (PositiveForm.formed member) typed
  · intro response
    obtain ⟨one,source,marked,_⟩ :=
      PositiveForm.respondsParent defined closed actual stable member rank typed response
    have available : Available h r (atom 4 i a) e := by
      refine ⟨one,?_,marked⟩
      intro challenge
      obtain ⟨u,v,mask,keep,confined⟩ := source challenge
      exact ⟨u,v,mask,keep,
        fun c f hit => (confined c f hit).mono (succ_le_of_lt below)⟩
    exact selected.availableTrue included actual stable available typed recorded visible

/-- A false visible universal now has a genuine same-family
counter continuation. The returned value has domain membership;
no selector permission is asserted without an actual proof. -/
theorem Records.counter
    (selected : Records h r recordCut records)
    (included : Free.Includes records (num 0) p s)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table → AtomicResponses.Family h r p s cut table)
    (stable : ExtendibleTables.Extendible F k old)
    (member : PositiveForm.Form a) (rank : Degree (atom 4 i a) degree)
    (below : lt degree r) (typed : Assignment.Admissible (names h) e)
    (recorded : lt (pair (atom 4 i a) e) recordCut)
    (visible : lt (pair (atom 4 i a) e) k)
    (denied : ¬ mark old (atom 4 i a) e) :
    ∃ value updated, names h value ∧ Next e i value updated ∧
      ∀ requested, ∃ cut fresh, le requested cut ∧ le k cut ∧
        lt (pair a updated) cut ∧ F cut fresh ∧
        ExtendibleTables.Prefix k old fresh ∧ ¬ mark fresh a updated ∧
        ExtendibleTables.Extendible F cut fresh := by
  apply RelativeResponses.notResponds defined closed
  exact fun response => denied
    ((selected.responseIff included defined closed actual stable member rank
      below typed recorded visible).mpr response)

/-- One actual finite selection supplies the reverse response law
simultaneously for every covered positive-body universal, at all
later stable histories. The old seed is retained literally, while
the enlarged family is displayed explicitly. -/
theorem saturatedResponses
    {seedP seedS : M}
    (seed : Live h seedP seedS) (joint : Joint h r)
    (large : le (num 16) r) (cut : M) :
    ∃ records p s table,
      Records h r cut records ∧ RankedLive h r records (num 0) ∧
      Live h p s ∧ Free.Includes seedP seedS p s ∧
      Free.Includes records (num 0) p s ∧
      AtomicResponses.Family h r p s cut table ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r p s) cut table ∧
      AtomicResponses.Family h r seedP seedS cut table ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) cut table ∧
      ∀ historyCut current,
        ExtendibleTables.Extendible (AtomicResponses.Family h r p s) historyCut current →
        ∀ i a e degree, PositiveForm.Form a → Degree (atom 4 i a) degree →
          lt degree r → Assignment.Admissible (names h) e →
          lt (pair (atom 4 i a) e) cut →
          lt (pair (atom 4 i a) e) historyCut →
            (mark current (atom 4 i a) e ↔
              RelativeResponses.Responds (AtomicResponses.Family h r p s)
                h historyCut current i a e) := by
  obtain ⟨records,p,s,table,selected,ranked,live,old,added,actual,stable,
      original,originalStable⟩ := saturatedFamily seed joint large cut
  refine ⟨records,p,s,table,selected,ranked,live,old,added,actual,stable,
    original,originalStable,?_⟩
  intro historyCut current continued i a e degree member rank below typed inside visible
  exact selected.responseIff added (AtomicResponses.familyDefined h r p s)
    (AtomicResponses.familyClosed h r p s) (fun _ _ good => good) continued member rank
    below typed inside visible

#print axioms Records.responseIff
#print axioms Records.counter
#print axioms saturatedResponses
end LTF.RULES.RankTail.LowerPositive
