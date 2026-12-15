import LTF.HUGE.Closed
import LTF.HUGE.Exchange
import LTF.HUGE.Scope

/-! Two fixed implications in ZFC suffice for all finite orders,
including nonstandard orders in a model of PA. Their checker has no
large-cardinal axiom at all. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.A.Model.Sequence (Prov)
open LTF.B.FromTape.Source
variable {M : Type} [Ops M]

/-- The scheme option is never available. Choice remains a fixed axiom. -/
def plain : SchemeData M := ⟨fun _ => False,num 0⟩

/-- If name 0 is a successor, E(0) implies H(0). Here the argument 0
is a variable name, not the zero numeral. -/
def seedFormula : M :=
  impS (succAt (num 1) (num 0)) (impS embeddings.body measures.body)

/-- Starting with variable 0, bind its two successors to 1 and then 0.
Only the final name is in the scope of the measure predicate. -/
def high : M :=
  previous (num 1) (num 0) (previous (num 0) (num 1) measures.body)

def collapseFormula : M := impS high embeddings.body

variable [IsPA M] {I : SchemeData M}

theorem includePlain (d : Definable (Prov (row I))) {q : M} (p : TheoremAt plain q) :
    TheoremAt I q :=
  convert d (I := plain) (fun _ _ impossible => False.elim impossible) p

theorem positiveOrders (p : TheoremAt plain (seedFormula : M)) : FromEmbedding M := by
  intro m a pos input
  obtain ⟨n,rfl⟩ := pos_is_succ pos
  obtain ⟨y,b,h,prev,rfl⟩ := numeralPrevious input
  rw [zero_add] at h
  subst y
  have d := definableProv (M := M) decodes_E
  have n1 : (num 1 : M) ≠ num 0 := by simp [num_inj]
  have b1 := numeralUnary d prev
  have g := unaryE (embeddings : SchemeData M)
  have k := unaryH (embeddings : SchemeData M)
  have f := Local.positive n1 b1 g k (includePlain d p)
  have wa := (b1.next (num 0)).1
  have r := Local.mapRight (num 0) wa g.1 k.1 f
  exact (Local.discharge ((wa.and g.1).ex (num 0)) r).closed

theorem allOrders (p : TheoremAt plain (collapseFormula : M)) : FromMeasure M := by
  intro m a input
  have d := definableProv (M := M) decodes_H
  have n1 : (num 1 : M) ≠ num 0 := by simp [num_inj]
  have na := numeralUnary d input
  have g := unaryE (measures : SchemeData M)
  have k := unaryH (measures : SchemeData M)
  have first := Local.exchange n1 (na.next (num 1)) k
  have second := Local.exchange (Ne.symm n1) na (k.previous (num 1))
  have upper : Typed measures (high : M) := ((k.previous (num 1)).previous (num 0)).1
  have use : Local measures [a] (impS high embeddings.body) :=
    .leaf (upper.imp g.1) (includePlain d p)
  have third := Local.mapRight (num 0) na.1 upper g.1 use
  have wt := ((na.next (num 1)).next (num 0)).1
  exact (Local.discharge ((wt.and k.1).ex (num 0)) ((first.chain second).chain third)).closed

end LTF.HUGE.Rows

namespace LTF.HUGE
open LTF.A.Model Rows
def Seed : Prop := ∀ (M : Type) [Ops M] [IsPA M], TheoremAt plain (seedFormula : M)
def Collapse : Prop := ∀ (M : Type) [Ops M] [IsPA M], TheoremAt plain (collapseFormula : M)

theorem instantiateSeed (p : Seed) : E_to_H := fun M _ _ => positiveOrders (p M)
theorem instantiateCollapse (p : Collapse) : H_to_E := fun M _ _ => allOrders (p M)

theorem fixedComparison (s : Seed) (c : Collapse) :
    Laver.Arith.PA (PureEquiv prfHuge Transfer.prfPlus) :=
  allPure (instantiateSeed s) (instantiateCollapse c)

#print axioms instantiateSeed
#print axioms instantiateCollapse
#print axioms fixedComparison
end LTF.HUGE
