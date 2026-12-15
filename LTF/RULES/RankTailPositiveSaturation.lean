import LTF.RULES.RankTailUniversalPrefix

/-! Finite saturation by actually available lower-rank positive
certificates. The finite selected source code is itself RankedLive,
proved by internal point-index induction and genuine mask merging.

This supplies simultaneous fresh distribution for every target body
in the internal universal-prefix fragment. A new table is selected
in the original atomic family; an arbitrary previously chosen prefix
is not assumed to extend after adding these certificates. -/
namespace LTF.RULES.RankTail.LowerPositive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h r cut p s seedP seedS : M}

/-- An actual fixed positive mark with challenge extensions already
confined to the stated strict rank. -/
def Available (h r c e : M) :=
  ∃ p, RankedLive h r p (num 0) ∧ mark p c e

theorem availableDefined (h r : M) : Definable₂ (Available h r (M := M)) := by
  unfold Definable₂ Available
  apply dp_ex
  exact dp_and
    (app₄ (R := fun r p s (_ : M) => RankedLive h r p s)
      (rankedUniform h) (dt_const r) (dt_var 0)
      (dt_const (num 0)) (dt_const (num 0)))
    (dp_mark (dt_var 0) (dt_var 1) (dt_var 2))

def Records (h r cut p : M) :=
  ∀ c e, mark p c e ↔ lt (pair c e) cut ∧ Available h r c e

theorem collect (h r cut : M) :
    ∃ p, lt p (pow (num 2) cut) ∧ Records h r cut p := by
  let P := fun point : M => ∃ c e,
    point = pair c e ∧ lt point cut ∧ Available h r c e
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_lt (dt_var 2) (dt_const cut))
        (app₂ (availableDefined h r) (dt_var 1) (dt_var 0)))
  obtain ⟨p,small,bits⟩ := Coded.boundedCode dp cut (by
    rintro point ⟨c,e,_,inside,_⟩
    exact inside)
  refine ⟨p,small,?_⟩
  intro c e
  change bit p (pair c e) ↔ _
  rw [bits]
  constructor
  · rintro ⟨d,f,equal,inside,property⟩
    obtain ⟨sameCode,sameEnv⟩ := pair_inj equal
    refine ⟨inside,?_⟩
    simpa only [← sameCode,← sameEnv] using property
  · exact fun property => ⟨c,e,rfl,property⟩

private def Collected (h r source upto : M) :=
  ∃ p s, RankedLive h r p s ∧
    ∀ c e, mark source c e → lt (pair c e) upto → mark p c e

private theorem collectedDefined (h r source : M) :
    Definable (Collected h r source) := by
  unfold Definable Collected
  apply dp_ex
  apply dp_ex
  apply dp_and
  · exact app₄ (R := fun r p s (_ : M) => RankedLive h r p s)
      (rankedUniform h) (dt_const r) (dt_var 1) (dt_var 0) (dt_const (num 0))
  · apply dp_all
    apply dp_all
    exact dp_imp (dp_mark (dt_const source) (dt_var 1) (dt_var 0))
      (dp_imp (dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_var 4))
        (dp_mark (dt_var 3) (dt_var 1) (dt_var 0)))

/-- A real jointly persistent source, not merely a list of separately
consistent positive marks. -/
theorem combineAvailable
    (every : ∀ c e, mark p c e → Available h r c e) :
    RankedLive h r p (num 0) := by
  have batch (upto : M) : Collected h r p upto := by
    apply induction_on upto (collectedDefined h r p)
    · refine ⟨num 0,num 0,?_,?_⟩
      · intro challenge
        refine ⟨num 0,num 0,Mask.empty h challenge,
          ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩,?_⟩
        intro c e hit
        exact hit.elim (fun yes => (not_lt_zero _ (Names.bit_lt yes)).elim)
          (fun no => (not_lt_zero _ (Names.bit_lt no)).elim)
      · intro c e _ impossible
        exact (not_lt_zero _ impossible).elim
    · intro index previous
      obtain ⟨u,v,live,old⟩ := previous
      by_cases needed : ∃ c e, index = pair c e ∧ mark p c e
      · obtain ⟨c,e,position,marked⟩ := needed
        obtain ⟨one,source,parent⟩ := every c e marked
        obtain ⟨a,d,joined,first,second⟩ := live.merge source
        refine ⟨a,d,joined,?_⟩
        intro c' f present small
        rcases lt_succ.mp small with lower | equal
        · exact first.1 c' f (old c' f present lower)
        · obtain ⟨rfl,rfl⟩ := pair_inj (equal.trans position)
          exact second.1 _ _ parent
      · refine ⟨u,v,live,?_⟩
        intro c e marked small
        rcases lt_succ.mp small with lower | equal
        · exact old c e marked lower
        · exact (needed ⟨c,e,equal.symm,marked⟩).elim
  obtain ⟨u,v,source,kept⟩ := batch p
  apply source.mono
  refine ⟨fun c e hit => kept c e hit (Names.bit_lt hit),?_⟩
  intro c e impossible
  exact (not_lt_zero _ (Names.bit_lt impossible)).elim

theorem Records.ranked (records : Records h r cut p) :
    RankedLive h r p (num 0) :=
  combineAvailable (fun c e hit => ((records c e).mp hit).2)

private theorem forgetSeeds {p s bound table : M}
    (keep : Free.Includes seedP seedS p s)
    (source : AtomicResponses.Family h r p s bound table) :
    AtomicResponses.Family h r seedP seedS bound table := by
  obtain ⟨a,d,u,v,mask,into,left,right,joint⟩ := source.1
  exact ⟨⟨a,d,u,v,mask,
    ⟨fun c e hit => into.1 c e (keep.1 c e hit),
      fun c e hit => into.2 c e (keep.2 c e hit)⟩,
    left,right,joint⟩,source.2⟩

/-- A fresh actual member of the original family can contain every
available lower-rank positive certificate in its finite query prefix.
The saturated code and its genuine liveness are also returned. -/
theorem saturatedFamily
    (seed : Live h seedP seedS) (joint : Joint h r)
    (large : le (num 16) r) (cut : M) :
    ∃ records p s table, Records h r cut records ∧
      RankedLive h r records (num 0) ∧
      Live h p s ∧ Free.Includes seedP seedS p s ∧
      Free.Includes records (num 0) p s ∧
      AtomicResponses.Family h r p s cut table ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r p s) cut table ∧
      AtomicResponses.Family h r seedP seedS cut table ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) cut table := by
  obtain ⟨records,_,selected⟩ := collect h r cut
  obtain ⟨p,s,expanded,old,added⟩ := seed.merge selected.ranked.live
  obtain ⟨table,actual,stable⟩ := AtomicResponses.complete expanded joint large cut
  exact ⟨records,p,s,table,selected,selected.ranked,expanded,old,added,
    actual,stable,forgetSeeds old actual,
    stable.map (fun _ _ good => forgetSeeds old good)⟩

/-- The same original-family table satisfies all covered source
distribution tails whose right body is an arbitrary internal positive
universal prefix over a quantifier-free matrix. No standard depth
bound, maximal table, or agreement with an independently chosen
reading appears in the statement. -/
theorem simultaneousDistribution
    (seed : Live h seedP seedS) (joint : Joint h r)
    (large : le (num 16) r) (cut : M) :
    ∃ table, AtomicResponses.Family h r seedP seedS cut table ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) cut table ∧
      ∀ i a b e degree,
        mark seedP (atom 4 i (atom 3 a b)) e →
        Degree (atom 4 i (atom 3 a b)) degree → le degree r →
        WF a → Absent i a → UniversalPrefix.Form b →
        Assignment.Admissible (names h) e →
        lt (pair (atom 3 a (atom 4 i b)) e) cut →
          mark table (atom 3 a (atom 4 i b)) e := by
  obtain ⟨records,p,s,table,selected,_,_,old,added,family,stable,original,originalStable⟩ :=
    saturatedFamily seed joint large cut
  refine ⟨table,original,originalStable,?_⟩
  intro i a b e degree marked rank below wa absent member typed small
  apply (AtomicResponses.prefixImplication stable typed small).mpr
  intro condition
  have leftSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.leftSmall 3 a (atom 4 i b))) small
  have targetSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.rightSmall 3 a (atom 4 i b))) small
  obtain ⟨one,certificate,asserted⟩ :=
    UniversalPrefix.distributionParent
      (AtomicResponses.familyDefined h r p s)
      (h := h) (ceiling := r) (seedP := p) (seedS := s)
      (fun _ _ good => good) stable (old.1 _ _ marked) rank below
      wa absent member typed leftSmall condition
  have available : Available h r (atom 4 i b) e := by
    refine ⟨one,?_,asserted⟩
    intro challenge
    obtain ⟨u,v,mask,keep,closed⟩ := certificate challenge
    exact ⟨u,v,mask,keep,fun c f hit => (closed c f hit).mono below⟩
  have collected : mark records (atom 4 i b) e :=
    (selected _ _).mpr ⟨targetSmall,available⟩
  have targetMember : RankSlice.Family r (atom 4 i b) := by
    obtain ⟨witness,live,hit⟩ := available
    exact live.closed _ _ (.inl hit)
  obtain ⟨actualP,actualS,u,v,_,keep,left,_,localTable⟩ := family.1
  have retained : mark u (atom 4 i b) e :=
    left.keeps targetMember (keep.1 _ _ (added.1 _ _ collected))
  exact (localTable.asserts typed targetSmall).1 retained

#print axioms availableDefined
#print axioms collect
#print axioms combineAvailable
#print axioms saturatedFamily
#print axioms simultaneousDistribution
end LTF.RULES.RankTail.LowerPositive
