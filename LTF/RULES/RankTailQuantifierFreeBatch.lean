import LTF.RULES.RankTailQuantifierFree

/-! Simultaneous fresh-distribution goals with quantifier-free right
bodies. A finite support of all genuinely true target universals is
constructed before selecting a table. Each target has a real strict
rank certificate, and PA finite induction merges them in one support.

The selected table belongs to the original atomic response family.
It is chosen afresh: extension of an arbitrary old prefix is not
claimed. One table satisfies every covered source goal at once. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
open AtomicPrefix (Value)
variable {M : Type} [Ops M] [IsPA M]
variable {h r cut p s u v seedP seedS table : M}

/-- The unbounded value domain is retained literally. Only the set
of universal source pairs to be asserted is finite. -/
def AllValues (h i body env : M) :=
  ∀ value updated, names h value → Next env i value updated → Value body updated

theorem valuesDefined (h : M) : Definable₃ (AllValues h (M := M)) := by
  unfold Definable₃ AllValues
  apply dp_all
  apply dp_all
  exact dp_imp (app₁ (Tower.defined h) (dt_var 1))
    (dp_imp (nextDef (dt_var 4) (dt_var 2) (dt_var 1) (dt_var 0))
      (app₂ AtomicPrefix.valueDefined (dt_var 3) (dt_var 0)))

def TrueUniversal (h r c e : M) :=
  RankSlice.Family r c ∧
    ∃ i body, c = atom 4 i body ∧ Form body ∧ AllValues h i body e

theorem trueUniversalDefined (h r : M) : Definable₂ (TrueUniversal h r (M := M)) := by
  unfold Definable₂ TrueUniversal
  apply dp_and
  · exact app₁ (RankSlice.familyDefined r) (dt_var 0)
  · apply dp_ex
    apply dp_ex
    refine dp_and ?_ (dp_and
      (app₁ defined (dt_var 0))
      (app₃ (valuesDefined h) (dt_var 1) (dt_var 0) (dt_var 3)))
    unfold atom
    exact dp_eq (dt_var 2) (dt_pair (dt_const (num 4))
      (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))

def TruePrefix (h r cut p : M) :=
  ∀ c e, mark p c e ↔ lt (pair c e) cut ∧ TrueUniversal h r c e

theorem collectTrue (h r cut : M) :
    ∃ p, lt p (pow (num 2) cut) ∧ TruePrefix h r cut p := by
  let P := fun point : M => ∃ c e,
    point = pair c e ∧ lt point cut ∧ TrueUniversal h r c e
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_ex
    exact dp_and
      (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_lt (dt_var 2) (dt_const cut))
        (app₂ (trueUniversalDefined h r) (dt_var 1) (dt_var 0)))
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

/-- Real finite merging, by internal point-index induction. The
support on the conclusion is the original finite code itself. -/
theorem trueSourcesRanked
    (truth : ∀ c e, mark p c e → TrueUniversal h r c e) :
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
        obtain ⟨member,i,body,shape,qf,values⟩ := truth c e marked
        subst c
        obtain ⟨_,degree,rank,below⟩ := member
        obtain ⟨one,source,parent,_⟩ := universalFromValues qf rank values
        have confined : RankedLive h r one (num 0) := by
          intro challenge
          obtain ⟨a,d,mask,keep,closed⟩ := source challenge
          exact ⟨a,d,mask,keep,
            fun c f hit => (closed c f hit).mono (succ_le_of_lt below)⟩
        obtain ⟨a,d,joined,first,second⟩ := live.merge confined
        refine ⟨a,d,joined,?_⟩
        intro c f present small
        rcases lt_succ.mp small with lower | equal
        · exact first.1 c f (old c f present lower)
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

theorem TruePrefix.ranked (records : TruePrefix h r cut p) :
    RankedLive h r p (num 0) :=
  trueSourcesRanked (fun c e hit => ((records c e).mp hit).2)

private theorem forgetSeeds {bound t : M}
    (keep : Free.Includes seedP seedS p s)
    (source : AtomicResponses.Family h r p s bound t) :
    AtomicResponses.Family h r seedP seedS bound t := by
  obtain ⟨a,d,u,v,mask,into,left,right,joint⟩ := source.1
  exact ⟨⟨a,d,u,v,mask,
    ⟨fun c e hit => into.1 c e (keep.1 c e hit),
      fun c e hit => into.2 c e (keep.2 c e hit)⟩,
    left,right,joint⟩,source.2⟩

/-- One actual table handles every quantifier-free-right distribution
of the original seed whose complete consequent is queried. The
antecedents need not be quantifier-free or have degree below the
target. All targets are collected before this table is selected. -/
theorem simultaneousDistribution
    (seed : Live h seedP seedS) (joint : Joint h r)
    (large : le (num 16) r) (cut : M) :
    ∃ table, AtomicResponses.Family h r seedP seedS cut table ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) cut table ∧
      ∀ i a b e degree,
        mark seedP (atom 4 i (atom 3 a b)) e →
        Degree (atom 4 i (atom 3 a b)) degree → le degree r →
        WF a → Absent i a → Form b →
        Assignment.Admissible (names h) e →
        lt (pair (atom 3 a (atom 4 i b)) e) cut →
          mark table (atom 3 a (atom 4 i b)) e := by
  obtain ⟨truthCode,_,records⟩ := collectTrue h r cut
  obtain ⟨p,s,expanded,old,trueTargets⟩ := seed.merge records.ranked.live
  obtain ⟨table,family,stable⟩ := AtomicResponses.complete expanded joint large cut
  refine ⟨table,forgetSeeds old family,
    stable.map (fun _ _ good => forgetSeeds old good),?_⟩
  intro i a b e degree marked rank below wa absent qf typed small
  apply (AtomicResponses.prefixImplication stable typed small).mpr
  intro condition
  have leftSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.leftSmall 3 a (atom 4 i b))) small
  have targetSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.rightSmall 3 a (atom 4 i b))) small
  have parentResponse :=
    AtomicResponses.parentRespondsBelow
      (h := h) (r := r) (seedP := p) (seedS := s) (k := cut) (t := table)
      (old.1 _ _ marked) rank below typed
  have response :=
    AtomicResponses.Responds.drop parentResponse wa absent typed leftSmall condition
  have values : AllValues h i b e := by
    intro value updated domain next
    exact eventualValue (h := h) (ceiling := r) (seedP := p) (seedS := s)
      (fun _ _ good => good) stable
      (response value updated domain next) qf
      (Assignment.preserves typed domain next.1)
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i b)
  have targetMember : RankSlice.Family r (atom 4 i b) :=
    ⟨RawTree.wfAllIntro i (formed qf),targetDegree,targetRank,
      lt_of_lt_of_le (DistRank.targetBelow rank targetRank) below⟩
  have asserted : mark truthCode (atom 4 i b) e :=
    (records _ _).mpr ⟨targetSmall,targetMember,i,b,rfl,qf,values⟩
  obtain ⟨actualP,actualS,u,v,_,keep,left,_,localTable⟩ := family.1
  have retained : mark u (atom 4 i b) e :=
    left.keeps targetMember (keep.1 _ _ (trueTargets.1 _ _ asserted))
  exact (localTable.asserts typed targetSmall).1 retained

#print axioms valuesDefined
#print axioms collectTrue
#print axioms trueSourcesRanked
#print axioms simultaneousDistribution
end LTF.RULES.RankTail.QuantifierFree
