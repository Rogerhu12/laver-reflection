import LTF.RULES.RankTailPersistent
import LTF.RULES.RankTailArchive

/-! The internal induction interface for strict-tail joint completion.
The degree variable ranges over the actual PA model. The atomic
base is proved from one real archive table. General joint completion
and its strong-induction step are not asserted here: consumers below
retain those proof obligations explicitly. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h r q p s c e : M}

/-- Every challenge extension is confined to the same strict degree
family. One table is then shared by all points in the query prefix. -/
def Joint (h r : M) :=
  ∀ p s, RankedLive h r p s →
    ∀ cut, ∃ t, GlobalFiniteTable h p s cut t

private theorem includesUniform : Definable₄ (Free.Includes (M := M)) := by
  unfold Definable₄ Free.Includes
  apply dp_and
  · apply dp_all
    apply dp_all
    exact dp_imp (dp_mark (dt_var 2) (dt_var 1) (dt_var 0))
      (dp_mark (dt_var 4) (dt_var 1) (dt_var 0))
  · apply dp_all
    apply dp_all
    exact dp_imp (dp_mark (dt_var 3) (dt_var 1) (dt_var 0))
      (dp_mark (dt_var 5) (dt_var 1) (dt_var 0))

theorem closedUniform :
    Definable₄ (fun r p s (_ : M) => RankPersistent.Closed r p s) := by
  unfold Definable₄ RankPersistent.Closed
  apply dp_all
  apply dp_all
  exact dp_imp
    (dp_or (dp_mark (dt_var 3) (dt_var 1) (dt_var 0))
      (dp_mark (dt_var 4) (dt_var 1) (dt_var 0)))
    (lowerFamilyDef (dt_var 2) (dt_var 1))

theorem rankedUniform (h : M) :
    Definable₄ (fun r p s (_ : M) => RankedLive h r p s) := by
  unfold Definable₄ RankedLive
  apply dp_all
  apply dp_ex
  apply dp_ex
  exact dp_and (maskDef h (dt_var 2) (dt_var 1) (dt_var 0))
    (dp_and
      (app₄ includesUniform (dt_var 4) (dt_var 5) (dt_var 1) (dt_var 0))
      (app₄ (R := fun r p s (_ : M) => RankPersistent.Closed r p s)
        closedUniform (dt_var 3) (dt_var 1) (dt_var 0) (dt_const (num 0))))

/-- This is definability in the internal rank, not an external
induction over standard syntax or standard natural numbers. -/
theorem jointDefined (h : M) : Definable (Joint h) := by
  unfold Definable Joint
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact app₄ (R := fun r p s (_ : M) => RankedLive h r p s)
      (rankedUniform h) (dt_var 2) (dt_var 1) (dt_var 0) (dt_const (num 0))
  · apply dp_all
    apply dp_ex
    exact app₄ (tableDefined h) (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0)

/-- The entire internal interval through 16 has a real joint base.
All asserted leaves then have strictly smaller degree than 16. -/
theorem jointAtomic (small : le r (num 16)) : Joint h r := by
  intro p s source cut
  exact source.live.lowJoint
    (fun c e hit => (source.closed c e hit).mono small) cut

/-- The source code is bounded by the actual finite support, at all
assignments. No enumeration of the internally finite mask is used. -/
theorem seedCodeBound (hit : mark p c e ∨ mark s c e) : lt c (add p s) := by
  rcases hit with yes | no
  · exact lt_of_lt_of_le (lt_trans (fst_lt_pair c e) (Names.bit_lt yes))
      (le_add_right p s)
  · exact lt_of_lt_of_le (lt_trans (fst_lt_pair c e) (Names.bit_lt no))
      (le_add_left p s)

/-- The degree bound comes from the proved nonincrease theorem,
including for nonstandard formula codes. -/
theorem seedClosed (formed : ∀ c e, mark p c e ∨ mark s c e → WF c) :
    RankPersistent.Closed (add p s) p s := by
  intro c e hit
  have wf := formed c e hit
  obtain ⟨rank,degree⟩ := KeyDegree.total c
  exact ⟨wf,rank,degree,
    lt_of_le_of_lt (KeyDegree.nonincrease wf degree) (seedCodeBound hit)⟩

theorem Live.seedRanked (source : Live h p s) :
    RankedLive h (add p s) p s :=
  rankedFromClosed source (seedClosed (fun c e hit => source.formed hit))

/-- This is only the PA induction rule applied to the proved
definable predicate. The actual step remains an explicit argument. -/
theorem jointInduction
    (step : ∀ r, (∀ q, lt q r → Joint h q) → Joint h r)
    (r : M) : Joint h r :=
  strong_induction_on r (jointDefined h) step

/-- Once the general internal joint theorem is proved, every new
live finite seed has joint tables. The rank is supplied by its
actual masks; it is not an additional premise on the seed. -/
theorem Live.jointOfAll
    (source : Live h p s) (allRanks : ∀ r, Joint h r) (cut : M) :
    ∃ t, GlobalFiniteTable h p s cut t :=
  allRanks (add p s) p s source.seedRanked cut

theorem Live.completeOfAll
    (source : Live h p s) (allRanks : ∀ r, Joint h r)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, CheckedTables.Family p s e cut t :=
  localCompletion (fun bound => source.jointOfAll allRanks bound) admitted cut

theorem Live.separateOfAll
    (source : Live h p s) (allRanks : ∀ r, Joint h r)
    (admitted : Assignment.Admissible (names h) e)
    (positive : mark p c e) (negative : mark s c e) : False := by
  obtain ⟨t,table⟩ := source.jointOfAll allRanks (S (pair c e))
  have asserted := table.asserts admitted (lt_succ_self (pair c e))
  exact asserted.2 negative (asserted.1 positive)

#print axioms jointDefined
#print axioms jointAtomic
#print axioms seedClosed
#print axioms Live.seedRanked
#print axioms jointInduction
#print axioms Live.jointOfAll
end LTF.RULES.RankTail
