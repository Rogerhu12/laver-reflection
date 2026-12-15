import LTF.RULES.RankTailCodedObservations
import LTF.RULES.FinitePreference

/-! Actual finite selection among the constructed coded candidates.
At each degree, satisfaction of all three window rule families takes
priority over the individual universal-key truth bits. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z out r key col : M}

def Best (h p s plan top bound z : M) :=
  FinitePreference.Ranked (Candidate h p s plan top bound)
    (Observation h plan) (S bound) top z

theorem choose (member : Candidate h p s plan top bound z) :
    ∃ out, Best h p s plan top bound out :=
  FinitePreference.maximizeRanked
    (candidateDefined h p s plan top bound) (observationDefined h plan)
    ⟨z,member⟩ (S bound) top

theorem Best.member (best : Best h p s plan top bound z) :
    Candidate h p s plan top bound z := best.1

private theorem keyColumnBelow (small : lt col (S bound))
    (column : col = S key) : lt key bound :=
  lt_of_lt_of_le (lt_succ_self key) (lt_succ.mp (column ▸ small))

private theorem rowCongruent
    (rules : MajorWindow.Valid (Terminal z) h plan r ↔
      MajorWindow.Valid (Terminal out) h plan r)
    (keys : ∀ key, lt key bound → UniversalAt r key →
      (Terminal z key ↔ Terminal out key))
    (small : lt col (S bound)) :
    Observation h plan z (pair r col) ↔ Observation h plan out (pair r col) := by
  constructor
  · intro yes
    apply observationAtPair.mpr
    rcases observationAtPair.mp yes with ⟨zero,valid⟩ | ⟨key,column,degree,truth⟩
    · exact .inl ⟨zero,rules.mp valid⟩
    · exact .inr ⟨key,column,degree,
        (keys key (keyColumnBelow small column) degree).mp truth⟩
  · intro yes
    apply observationAtPair.mpr
    rcases observationAtPair.mp yes with ⟨zero,valid⟩ | ⟨key,column,degree,truth⟩
    · exact .inl ⟨zero,rules.mpr valid⟩
    · exact .inr ⟨key,column,degree,
        (keys key (keyColumnBelow small column) degree).mpr truth⟩

private theorem rowMonotone
    (rules : MajorWindow.Valid (Terminal z) h plan r →
      MajorWindow.Valid (Terminal out) h plan r)
    (keys : ∀ key, lt key bound → UniversalAt r key →
      Terminal z key → Terminal out key)
    (small : lt col (S bound))
    (yes : Observation h plan z (pair r col)) :
    Observation h plan out (pair r col) := by
  apply observationAtPair.mpr
  rcases observationAtPair.mp yes with ⟨zero,valid⟩ | ⟨key,column,degree,truth⟩
  · exact .inl ⟨zero,rules valid⟩
  · exact .inr ⟨key,column,degree,
      keys key (keyColumnBelow small column) degree truth⟩

/-- A genuine recoded patch cannot gain a universal-key truth at
its degree while preserving the actual earlier observations and
all truths at this degree. Current-degree rule validity is included. -/
theorem Best.noKeyImprovement
    (best : Best h p s plan top bound z)
    (candidate : Candidate h p s plan top bound out)
    (lower : lt r top) (small : lt key bound) (degree : UniversalAt r key)
    (earlierRules : ∀ q, lt q r →
      (MajorWindow.Valid (Terminal z) h plan q ↔
        MajorWindow.Valid (Terminal out) h plan q))
    (earlierKeys : ∀ q, lt q r → ∀ key, lt key bound → UniversalAt q key →
      (Terminal z key ↔ Terminal out key))
    (keepRules : MajorWindow.Valid (Terminal z) h plan r →
      MajorWindow.Valid (Terminal out) h plan r)
    (keepKeys : ∀ key, lt key bound → UniversalAt r key →
      Terminal z key → Terminal out key)
    (old : ¬ Terminal z key) (fresh : Terminal out key) : False := by
  have agreement := FinitePreference.Ranked.monotoneRow
    (observationDefined h plan) best candidate lower
    (fun q col lowQ lowCol => rowCongruent
      (earlierRules q lowQ) (earlierKeys q lowQ) lowCol)
    (fun col lowCol yes => rowMonotone keepRules keepKeys lowCol yes)
  have yes := (agreement (S key) (succ_lt_succ small)).mpr
    (observationKey.mpr ⟨degree,fresh⟩)
  exact old (observationKey.mp yes).2

/-- Rule validity is the first observation at its degree. A repair
of that observation need not preserve same-degree truth bits. -/
theorem Best.noRuleImprovement
    (best : Best h p s plan top bound z)
    (candidate : Candidate h p s plan top bound out) (lower : lt r top)
    (earlierRules : ∀ q, lt q r →
      (MajorWindow.Valid (Terminal z) h plan q ↔
        MajorWindow.Valid (Terminal out) h plan q))
    (earlierKeys : ∀ q, lt q r → ∀ key, lt key bound → UniversalAt q key →
      (Terminal z key ↔ Terminal out key))
    (old : ¬ MajorWindow.Valid (Terminal z) h plan r)
    (fresh : MajorWindow.Valid (Terminal out) h plan r) : False := by
  apply FinitePreference.Ranked.noRepair best candidate lower (zero_lt_succ bound)
  · intro q col lowQ lowCol
    exact rowCongruent (earlierRules q lowQ) (earlierKeys q lowQ) lowCol
  · intro col below
    exact (not_lt_zero col below).elim
  · exact fun yes => old (observationRules.mp yes)
  · exact observationRules.mpr fresh

/-- This maximum is produced for every later response mask.
Both the finite key bound and its source challenge precede that mask;
there is no assumed candidate-nonemptiness field. -/
theorem prepareBest {seed n start bottom : M}
    (lowerJoint : ∀ q, lt q top → Joint h q)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom) (requested : M) :
    ∃ bound b, le requested b ∧
      (∀ c e key, lt (pair c e) bottom →
        Key.Graph (num 0) e c key → lt key bound) ∧
      ∀ p s, Mask h b p s → RankPersistent.Closed top p s →
        ∃ z, Best h p s plan top bound z := by
  obtain ⟨bound,b,large,keys,ready⟩ := prepare lowerJoint built within first requested
  refine ⟨bound,b,large,keys,?_⟩
  intro p s source closed
  obtain ⟨z,candidate⟩ := ready p s source closed
  exact choose candidate

#print axioms choose
#print axioms Best.noKeyImprovement
#print axioms Best.noRuleImprovement
#print axioms prepareBest
end LTF.RULES.RankTail.Coded
