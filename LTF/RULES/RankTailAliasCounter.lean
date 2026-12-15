import LTF.RULES.RankTailWindowFiniteCounter
import LTF.RULES.RankTailAtomicPrefix

/-! A fixed universal key does not bound the value supplied by one of
its actual self aliases. The example below has a fixed equality body
and the empty original assignment. Arbitrarily large finite ordinal
names give genuine body counterexamples at admitted same-key aliases.

This concerns the size of the displayed counter witness. It does not
deny the existence of a different small counterexample, and makes no
claim that these aliases lie in one fixed plan window. -/
namespace LTF.RULES.RankTail.CounterAlias
open Laver.Arith (Term)
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]

def body : M := atom 0 (num 1) (num 0)
def head : M := atom 4 (num 1) body

private theorem zeroPair : pair (num 0) (num 0) = (num 1 : M) :=
  sound (A.Outer.norm (G.UnitPA.pack (.num 0) (.num 0) : Term 0)) Fin.elim0

private theorem oneDomain (h : M) : names h (num 1) := by
  change Names.domain (num 1) h
  have finite : Names.domain (Names.ord (num 0) (num 0)) h :=
    Names.finite_dom (num 0) h
  rw [Names.numeral_label,zeroPair] at finite
  exact finite

private theorem nilAdmitted (h : M) :
    Assignment.Admissible (names h) (num 0 : M) := by
  intro i value lookup
  have equal := Diagonal.unique lookup (Assignment.nilValue i)
  exact equal.symm ▸ oneDomain h

private theorem atChange {i a e f value first second : M}
    (step : Assignment.Change e i value f)
    (left : Key.Graph (num 0) e (atom 4 i a) first)
    (right : Key.Graph (num 0) f (atom 4 i a) second) :
    first = second := by
  obtain ⟨u,inside,rfl,adds,firstBody⟩ := left.all
  obtain ⟨v,outside,rfl,otherAdds,secondBody⟩ := right.all
  have hidden : bit u i := (adds i).mpr (.inr rfl)
  have same := Key.uniform
    (fun j => (adds j).trans (otherAdds j).symm)
    (Key.Outside.changed hidden step) firstBody secondBody
  rw [same]

theorem formed : LA2.Checker.WF (body : M) :=
  RawTree.wfEqIntro (num 1) (num 0)

/-- The key and the original assignment are fixed before the proposed
value bound. Every returned alias is an actual least update, is
admitted at every height, and has a genuinely false equality body. -/
theorem unbounded :
    ∃ key, Key.Graph (num 0) (num 0) (head : M) key ∧
      ∀ bound, ∃ value env,
        lt bound value ∧
        (∀ h, names h value) ∧
        Next (num 0) (num 1) value env ∧
        (∀ h, Assignment.Admissible (names h) env) ∧
        Key.Graph (num 0) env head key ∧
        (∀ z, ¬ Truncate.Read (Coded.Terminal z) body env) ∧
        ¬ chart selector (num 1) body (num 0) value ∧
        (∀ name, ¬ Lookup (num 0) name value) := by
  obtain ⟨key,original⟩ := Key.total (num 0 : M) head (num 0)
  refine ⟨key,original,?_⟩
  intro bound
  let budget : M := Tower.lim (S (S (add (num 0) body)))
  let stage := S (add bound (add budget (num 1)))
  let value := Names.ord (num 0) stage
  have stageSmall : lt stage value := by
    dsimp [value]
    rw [Names.numeral_label]
    exact snd_lt_pair _ _
  have totalSmall : lt (add bound (add budget (num 1))) value :=
    lt_trans (lt_succ_self _) stageSmall
  have boundSmall : lt bound value :=
    lt_of_le_of_lt (le_add_right bound (add budget (num 1))) totalSmall
  have budgetSmall : lt budget value :=
    lt_of_le_of_lt (le_trans (le_add_right budget (num 1))
      (le_add_left bound (add budget (num 1)))) totalSmall
  have oneSmall : lt (num 1) value :=
    lt_of_le_of_lt (le_trans (le_add_left budget (num 1))
      (le_add_left bound (add budget (num 1)))) totalSmall
  have unequal : value ≠ num 1 := by
    intro equal
    exact (not_lt_of_le (le_refl (num 1))) (equal ▸ oneSmall)
  have domain : ∀ h, names h value := fun h => Names.finite_dom stage h
  obtain ⟨env,next⟩ := Choice.nextExists (num 0 : M) (num 1) value
  have typed : ∀ h, Assignment.Admissible (names h) env :=
    fun h => Assignment.preserves (nilAdmitted h) (domain h) next.1
  obtain ⟨other,aliasGraph⟩ := Key.total env head (num 0)
  have same : key = other := atChange next.1 original aliasGraph
  have different : (num 0 : M) ≠ num 1 := by
    intro equal
    have impossible : (0 : Nat) = 1 := num_inj.mp equal
    cases impossible
  have right : Lookup env (num 0) (num 1) :=
    next.1.2 (num 0) different (num 1) (Assignment.nilValue (num 0))
  refine ⟨value,env,boundSmall,domain,next,typed,same.symm ▸ aliasGraph,?_,?_,?_⟩
  · intro z yes
    exact unequal ((Coded.equality z next.1.1 right).mp yes)
  · intro selected
    exact lt_asymm budgetSmall ((Tower.eligible (num 1) body (num 0) value).mp selected).1
  · intro name lookup
    exact unequal (Diagonal.unique lookup (Assignment.nilValue name))

/-- These are actual self-counter endpoints for the fixed original
head. The supplied witness is beyond any proposed bound; this does
not assert that every counter witness must be large. -/
theorem unboundedCounter (h z bound : M) :
    ∃ key value env,
      Key.Graph (num 0) (num 0) (head : M) key ∧
      Key.Graph (num 0) env head key ∧
      Assignment.Admissible (names h) env ∧
      lt bound value ∧ names h value ∧
      Next (num 0) (num 1) value env ∧
      ¬ Truncate.Read (Coded.Terminal z) body env ∧
      ¬ chart selector (num 1) body (num 0) value ∧
      FiniteTests.Counter (Coded.Terminal z) h (S value) (num 1) (num 0) body := by
  obtain ⟨key,original,arbitrarilyLarge⟩ := unbounded (M := M)
  obtain ⟨value,env,large,domain,next,typed,aliasGraph,denied,notSelected,_⟩ :=
    arbitrarilyLarge bound
  exact ⟨key,value,env,original,aliasGraph,typed h,large,domain h,next,
    denied z,notSelected,⟨value,env,lt_succ_self _,domain h,next,denied z⟩⟩

/-- If this fixed head is read true, the same alias gives a real
failed self implication. This statement does not supply a source
marker or a bounded-window hypothesis. -/
theorem selfFailure {z env key : M}
    (original : Key.Graph (num 0) (num 0) (head : M) key)
    (aliasGraph : Key.Graph (num 0) env head key)
    (headTrue : Truncate.Read (Coded.Terminal z) head (num 0))
    (bodyFalse : ¬ Truncate.Read (Coded.Terminal z) body env) :
    ¬ Truncate.Read (Coded.Terminal z) (atom 3 head body) env := by
  have aliasTrue : Truncate.Read (Coded.Terminal z) head env :=
    (Truncate.readAt aliasGraph).mpr ((Truncate.readAt original).mp headTrue)
  intro law
  exact bodyFalse ((Truncate.implication (Coded.terminalDefined z) head body env).mp law aliasTrue)

#print axioms unbounded
#print axioms unboundedCounter
#print axioms selfFailure
end LTF.RULES.RankTail.CounterAlias
