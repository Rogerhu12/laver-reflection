import LTF.RULES.RankTailAtomicReading

/-! A later assignment may contain more keys than the fixed
refutation. Its bounded key prefix preserves the complete Boolean
reading of every formula whose value key lies in that prefix. -/
namespace LTF.RULES.BooleanValue
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → Prop} {bound key : M}

theorem truthBelow (predicate : Definable P)
    (same : ∀ c, lt c bound → (P c ↔ Q c))
    (inside : lt key bound) : Truth P key ↔ Truth Q key := by
  obtain ⟨table,first⟩ := complete predicate (S key)
  have second : Table Q (S key) table := by
    refine ⟨first.1,?_⟩
    intro c small terminal
    exact (first.2 c small terminal).trans
      (same c (lt_of_lt_of_le small (succ_le_of_lt inside)))
  exact (first.read (lt_succ_self key)).symm.trans
    (second.read (lt_succ_self key))

#print axioms truthBelow
end LTF.RULES.BooleanValue

namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {bound first second c e key : M}

def KeyPrefix (bound first second : M) :=
  ∀ key, lt key bound → (bit first key ↔ bit second key)

theorem KeyPrefix.symm (same : KeyPrefix bound first second) :
    KeyPrefix bound second first :=
  fun key small => (same key small).symm

theorem restrictKeys (code bound : M) :
    ∃ small, lt small (pow (num 2) bound) ∧ KeyPrefix bound code small := by
  have predicate : Definable (fun key : M => bit code key) := by
    unfold Definable
    exact dp_bit (dt_const code) (dt_var 0)
  obtain ⟨small,bounded,matching⟩ := comprehension predicate bound
  exact ⟨small,bounded,fun key low => (matching key low).symm⟩

theorem KeyPrefix.terminals (same : KeyPrefix bound first second)
    (small : lt key bound) : Terminal first key ↔ Terminal second key := by
  unfold Terminal
  exact or_congr Iff.rfl (and_congr Iff.rfl (same key small))

theorem KeyPrefix.read (same : KeyPrefix bound first second)
    (graph : Key.Graph (num 0) e c key) (small : lt key bound) :
    Truncate.Read (Terminal first) c e ↔
      Truncate.Read (Terminal second) c e :=
  (Truncate.readAt graph).trans
    ((BooleanValue.truthBelow (terminalDefined first)
      (fun _ low => same.terminals low) small).trans
        (Truncate.readAt graph).symm)

#print axioms restrictKeys
#print axioms KeyPrefix.terminals
#print axioms KeyPrefix.read
end LTF.RULES.RankTail.Coded
