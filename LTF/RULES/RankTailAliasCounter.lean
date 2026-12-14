import LTF.RULES.RankTailWindowFiniteCounter
import LTF.RULES.RankTailAtomicPrefix

/-! Same-key self aliases can return arbitrarily large counters.
This does not deny another small counter or assert a fixed window. -/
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
  have finite := Names.finite_dom (num 0 : M) h
  simpa only [Names.numeral_label,zeroPair] using finite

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

/-- An actual self-counter, not a lower bound for all counters. -/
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

/-- A failed self row conditional on the head reading true.
No source marker or bounded-window hypothesis is supplied. -/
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
