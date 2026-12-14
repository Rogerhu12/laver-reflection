import LTF.RULES.EventualCompletion
import LTF.RULES.CheckedTables
import LTF.RULES.CatalogueTable

/-! Sufficiently challenged original masks have one completion for
all checked logical rules in an arbitrary internal prefix. The bound
is uniform over the masks. This strengthens existence for persistent
seeds without changing the original sign semantics. -/
namespace LTF.RULES.EventualChecked
open LTF.A.Model LTF.H6
open Tower (names selector)
open Choice (chart)
open CheckedTables (Family)
variable {M : Type} [Ops M] [IsPA M]
variable {h e cut p s t c : M}

/-- The zero support packages only the laws, independently of the
query assignment. No original positive information is discarded when
these laws are restored to a concrete compatible table. -/
def Rules (cut t : M) := Family (num 0) (num 0) (num 0) cut t

theorem rulesDefined (cut : M) : Definable (Rules cut (M := M)) := by
  unfold Definable Rules
  exact app₂ (CheckedTables.defined (num 0) (num 0) (num 0))
    (dt_const cut) (dt_var 0)

theorem eraseSupport (table : Family p s e cut t) : Rules cut t := by
  refine ⟨⟨table.1.1,?_⟩,table.2⟩
  intro c small
  constructor
  · intro hit
    exact (not_lt_zero _ (Names.bit_lt hit)).elim
  · intro hit
    exact (not_lt_zero _ (Names.bit_lt hit)).elim

theorem restore (table : Free.Compatible p s cut e t) (rules : Rules cut t) :
    Family p s e cut t := ⟨table,rules.2⟩

/-- Every raw family, including all binders, is satisfied by this
same completion; only the source challenge is enlarged. -/
theorem complete (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ bound, ∀ b, le bound b → ∀ p s,
      Free.Mask (names h) (chart selector) b p s →
      ∃ t, Family p s e cut t := by
  have allLive : ∀ p s, Stable.Live (names h) (chart selector) p s →
      ∃ t, Free.Compatible p s cut e t ∧ Rules cut t := by
    intro p s live
    obtain ⟨t,table⟩ := CheckedTables.inhabited live admitted cut
    exact ⟨t,table.1,eraseSupport table⟩
  obtain ⟨bound,completion⟩ := EventualCompletion.eventuallyAbove
    (rulesDefined cut) allLive
  refine ⟨bound,?_⟩
  intro b higher p s mask
  obtain ⟨t,table,rules⟩ := completion b higher p s mask
  exact ⟨t,restore table rules⟩

theorem preservePositive (admitted : Assignment.Admissible (names h) e)
    (positive : Free.Positive (names h) (chart selector) c e) (small : lt c cut) :
    ∀ b, ∃ p s, Free.Mask (names h) (chart selector) b p s ∧
      (∃ t, Family p s e cut t) ∧ ∀ t, Family p s e cut t → bit t c := by
  obtain ⟨bound,completion⟩ := complete admitted cut
  intro b
  obtain ⟨p,s,mask,forced⟩ := positive (add b bound)
  exact ⟨p,s,Free.weakenBound mask (le_add_right b bound),
    completion (add b bound) (le_add_left b bound) p s mask,
    fun t table => (forced t (table.1.atCode small)).mpr trivial⟩

/-- Absence of an original persistent denial is weaker than
original positivity. It is nevertheless proved for every actual
raw or strengthened compiled logical instance. -/
theorem notNegative (admitted : Assignment.Admissible (names h) e)
    {o : M} (origin : LA2.Checker.Cases o c ∨ RawCatalogue.Built o c) :
    ¬ Free.Negative (names h) (chart selector) c e := by
  intro no
  obtain ⟨bound,completion⟩ := complete admitted (S c)
  obtain ⟨p,s,mask,forced⟩ := no bound
  obtain ⟨t,table⟩ := completion bound (le_refl bound) p s mask
  apply (forced t table.1).mp
  rcases origin with direct | compiled
  · exact table.logical direct (lt_succ_self c)
  · exact CatalogueTable.built table.1.1 table.2.2.1 table.2.2.2.2.1
      compiled (lt_succ_self c)

#print axioms complete
#print axioms preservePositive
#print axioms notNegative
end LTF.RULES.EventualChecked
