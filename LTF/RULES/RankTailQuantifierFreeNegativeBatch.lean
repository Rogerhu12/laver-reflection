import LTF.RULES.RankTailQuantifierFreeNegative

/-! The actual negative diagram for quantifier-free-body universals
at height zero. Every negative entry has one genuine permitted
counter and a real ranked singleton. PA point-index induction merges
the whole internally finite diagram before any challenge is chosen.
The existing positive diagram is reused to obtain both signs. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {r cut p s u v : M}

/-- False entries are restricted to actual admitted valuations;
this is the hypothesis needed by the small-counter construction. -/
def FalseUniversal (r c e : M) :=
  RankSlice.Family r c ∧ Assignment.Admissible (names (num 0)) e ∧
    ∃ i body, c = atom 4 i body ∧ Form body ∧ ¬ AllValues (num 0) i body e

theorem falseUniversalDefined (r : M) :
    Definable₂ (FalseUniversal r (M := M)) := by
  unfold Definable₂ FalseUniversal
  apply dp_and
  · exact app₁ (RankSlice.familyDefined r) (dt_var 0)
  · apply dp_and
    · exact SelfInner.admittedDef (dt_const (num 0)) (dt_var 1)
    · apply dp_ex
      apply dp_ex
      refine dp_and ?_ (dp_and
        (app₁ defined (dt_var 0))
        (dp_not (app₃ (valuesDefined (num 0)) (dt_var 1) (dt_var 0) (dt_var 3))))
      unfold atom
      exact dp_eq (dt_var 2) (dt_pair (dt_const (num 4))
        (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))

def FalsePrefix (r cut s : M) :=
  ∀ c e, mark s c e ↔ lt (pair c e) cut ∧ FalseUniversal r c e

theorem collectFalse (r cut : M) :
    ∃ s, lt s (pow (num 2) cut) ∧ FalsePrefix r cut s := by
  let P := fun point : M => ∃ c e,
    point = pair c e ∧ lt point cut ∧ FalseUniversal r c e
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_ex
    exact dp_and
      (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_lt (dt_var 2) (dt_const cut))
        (app₂ (falseUniversalDefined r) (dt_var 1) (dt_var 0)))
  obtain ⟨s,small,bits⟩ := Coded.boundedCode dp cut (by
    rintro point ⟨c,e,_,inside,_⟩
    exact inside)
  refine ⟨s,small,?_⟩
  intro c e
  change bit s (pair c e) ↔ _
  rw [bits]
  constructor
  · rintro ⟨d,f,equal,inside,property⟩
    obtain ⟨sameCode,sameEnv⟩ := pair_inj equal
    refine ⟨inside,?_⟩
    simpa only [← sameCode,← sameEnv] using property
  · exact fun property => ⟨c,e,rfl,property⟩

private def NegativeCollected (r source upto : M) :=
  ∃ p s, RankedLive (num 0) r p s ∧
    ∀ c e, mark source c e → lt (pair c e) upto → mark s c e

private theorem negativeCollectedDefined (r source : M) :
    Definable (NegativeCollected r source (M := M)) := by
  unfold Definable NegativeCollected
  apply dp_ex
  apply dp_ex
  apply dp_and
  · exact app₄ (R := fun r p s (_ : M) => RankedLive (num 0) r p s)
      (rankedUniform (num 0)) (dt_const r) (dt_var 1) (dt_var 0) (dt_const (num 0))
  · apply dp_all
    apply dp_all
    exact dp_imp (dp_mark (dt_const source) (dt_var 1) (dt_var 0))
      (dp_imp (dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_var 4))
        (dp_mark (dt_var 2) (dt_var 1) (dt_var 0)))

/-- Each finite induction step merges the actual ranked negative
singleton. The conclusion concerns exactly the original source
code; its challenge extensions contain the needed atomic supports. -/
theorem falseSourcesRanked
    (truth : ∀ c e, mark s c e → FalseUniversal r c e) :
    RankedLive (num 0) r (num 0) s := by
  have batch (upto : M) : NegativeCollected r s upto := by
    apply induction_on upto (negativeCollectedDefined r s)
    · refine ⟨num 0,num 0,?_,?_⟩
      · intro challenge
        refine ⟨num 0,num 0,Mask.empty (num 0) challenge,
          ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩,?_⟩
        intro c e hit
        exact hit.elim (fun yes => (not_lt_zero _ (Names.bit_lt yes)).elim)
          (fun no => (not_lt_zero _ (Names.bit_lt no)).elim)
      · intro c e _ impossible
        exact (not_lt_zero _ impossible).elim
    · intro index previous
      obtain ⟨u,v,live,old⟩ := previous
      by_cases needed : ∃ c e, index = pair c e ∧ mark s c e
      · obtain ⟨c,e,position,marked⟩ := needed
        obtain ⟨member,admitted,i,body,shape,qf,denied⟩ := truth c e marked
        subst c
        obtain ⟨_,degree,rank,below⟩ := member
        obtain ⟨one,source,parent,_⟩ :=
          negativeUniversalFromValues qf rank admitted denied
        have confined : RankedLive (num 0) r (num 0) one := by
          intro challenge
          obtain ⟨a,d,mask,keep,closed⟩ := source challenge
          exact ⟨a,d,mask,keep,
            fun c f hit => (closed c f hit).mono (succ_le_of_lt below)⟩
        obtain ⟨a,d,joined,first,second⟩ := live.merge confined
        refine ⟨a,d,joined,?_⟩
        intro c f present small
        rcases lt_succ.mp small with lower | equal
        · exact first.2 c f (old c f present lower)
        · obtain ⟨rfl,rfl⟩ := pair_inj (equal.trans position)
          exact second.2 _ _ parent
      · refine ⟨u,v,live,?_⟩
        intro c e marked small
        rcases lt_succ.mp small with lower | equal
        · exact old c e marked lower
        · exact (needed ⟨c,e,equal.symm,marked⟩).elim
  obtain ⟨u,v,source,kept⟩ := batch s
  apply source.mono
  refine ⟨?_,fun c e hit => kept c e hit (Names.bit_lt hit)⟩
  intro c e impossible
  exact (not_lt_zero _ (Names.bit_lt impossible)).elim

theorem FalsePrefix.ranked (records : FalsePrefix r cut s) :
    RankedLive (num 0) r (num 0) s :=
  falseSourcesRanked (fun c e hit => ((records c e).mp hit).2)

def SignedPrefix (r cut p s : M) :=
  TruePrefix (num 0) r cut p ∧ FalsePrefix r cut s

def TwoSignCover (r cut p s : M) :=
  ∀ c e, lt (pair c e) cut →
    (TrueUniversal (num 0) r c e → mark p c e) ∧
    (FalseUniversal r c e → mark s c e)

theorem twoSignCoverDefined (r cut : M) :
    Definable₂ (TwoSignCover r cut (M := M)) := by
  unfold Definable₂ TwoSignCover
  apply dp_all
  apply dp_all
  exact dp_imp (dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_const cut))
    (dp_and
      (dp_imp (app₂ (trueUniversalDefined (num 0) r) (dt_var 1) (dt_var 0))
        (dp_mark (dt_var 2) (dt_var 1) (dt_var 0)))
      (dp_imp (app₂ (falseUniversalDefined r) (dt_var 1) (dt_var 0))
        (dp_mark (dt_var 3) (dt_var 1) (dt_var 0))))

theorem collectSigns (r cut : M) :
    ∃ p s, lt p (pow (num 2) cut) ∧ lt s (pow (num 2) cut) ∧
      SignedPrefix r cut p s := by
  obtain ⟨p,positive,yes⟩ := collectTrue (num 0) r cut
  obtain ⟨s,negative,no⟩ := collectFalse r cut
  exact ⟨p,s,positive,negative,yes,no⟩

theorem SignedPrefix.ranked (records : SignedPrefix r cut p s) :
    RankedLive (num 0) r p s := by
  have positive : RankedLive (num 0) r p (num 0) := records.1.ranked
  have negative : RankedLive (num 0) r (num 0) s := records.2.ranked
  obtain ⟨u,v,source,left,right⟩ := positive.merge negative
  exact source.mono ⟨left.1,right.2⟩

theorem SignedPrefix.covers (records : SignedPrefix r cut p s) :
    TwoSignCover r cut p s :=
  fun c e small => ⟨fun yes => (records.1 c e).mpr ⟨small,yes⟩,
    fun no => (records.2 c e).mpr ⟨small,no⟩⟩

theorem TwoSignCover.mono (covers : TwoSignCover r cut p s)
    (keep : Free.Includes p s u v) : TwoSignCover r cut u v :=
  fun c e small => ⟨fun yes => keep.1 c e ((covers c e small).1 yes),
    fun no => keep.2 c e ((covers c e small).2 no)⟩

/-- Both semantic signs are inserted into an actual response mask.
The new response is at the same challenge and includes every old
mark. No joint-table existence or new truth assumption is supplied. -/
theorem attachTwoSignsMask {challenge : M}
    (source : Mask (num 0) challenge p s) (r cut : M) :
    ∃ u v, Mask (num 0) challenge u v ∧ Free.Includes p s u v ∧
      TwoSignCover r cut u v := by
  obtain ⟨a,d,_,_,records⟩ := collectSigns r cut
  obtain ⟨a',d',newMask,into,_⟩ := records.ranked challenge
  obtain ⟨u,v,mask,old,new⟩ :=
    _root_.LTF.RULES.RankTail.merge source newMask
  exact ⟨u,v,mask,old,(records.covers.mono into).mono new⟩

theorem attachTwoSignsRanked (source : RankedLive (num 0) r p s) (cut : M) :
    ∃ u v, RankedLive (num 0) r u v ∧ Free.Includes p s u v ∧
      TwoSignCover r cut u v := by
  obtain ⟨a,d,_,_,records⟩ := collectSigns r cut
  obtain ⟨u,v,live,old,new⟩ := source.merge records.ranked
  exact ⟨u,v,live,old,records.covers.mono new⟩

/-- Any actual joint table for the enlarged support reads each
covered admitted QF-body universal by its full-domain semantics. -/
theorem TwoSignCover.read {i body env table : M}
    (covers : TwoSignCover r cut p s)
    (joint : GlobalFiniteTable (num 0) p s cut table)
    (member : RankSlice.Family r (atom 4 i body))
    (qf : Form body) (typed : Assignment.Admissible (names (num 0)) env)
    (small : lt (pair (atom 4 i body) env) cut) :
    mark table (atom 4 i body) env ↔ AllValues (num 0) i body env := by
  have assertions := joint.asserts typed small
  constructor
  · intro yes
    apply Classical.byContradiction
    intro denied
    have negative : FalseUniversal r (atom 4 i body) env :=
      ⟨member,typed,i,body,rfl,qf,denied⟩
    exact assertions.2 ((covers _ _ small).2 negative) yes
  · intro values
    have positive : TrueUniversal (num 0) r (atom 4 i body) env :=
      ⟨member,i,body,rfl,qf,values⟩
    exact assertions.1 ((covers _ _ small).1 positive)

#print axioms falseUniversalDefined
#print axioms collectFalse
#print axioms falseSourcesRanked
#print axioms collectSigns
#print axioms SignedPrefix.ranked
#print axioms attachTwoSignsMask
#print axioms attachTwoSignsRanked
#print axioms TwoSignCover.read
end LTF.RULES.RankTail.QuantifierFree
