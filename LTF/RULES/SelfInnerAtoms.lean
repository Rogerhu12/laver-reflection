import LTF.RULES.SelfInnerCoherence
import LTF.H6.FreeAtoms

/-! Exact atomic readings for the corrected inner masks. A decided
original formula keeps both signs, and coherence at admissible
assignments prevents any new opposite decision. -/
namespace LTF.RULES.SelfInner
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names selector)
open Choice (chart atomT val_atom lookupF sat_lookup assignedF sat_assigned)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {h c e i j x y : M} {P : Prop}

theorem realized (admitted : Assignment.Admissible (names h) e)
    (source : BoolSigns.Realizes (names h) (chart selector) e c P) :
    (Positive (names h) (chart selector) c e ↔ P) ∧
    (Negative (names h) (chart selector) c e ↔ ¬ P) := by
  have old := Free.realized source
  have yes : P → Positive (names h) (chart selector) c e :=
    fun hp => fromPositive (old.1.mpr hp)
  have no : ¬ P → Negative (names h) (chart selector) c e :=
    fun hp => fromNegative (old.2.mpr hp)
  exact ⟨⟨fun positive => Classical.byContradiction
      (fun notP => exclude admitted positive (no notP)),yes⟩,
    ⟨fun negative hp => exclude admitted (yes hp) negative,no⟩⟩

theorem equality (admitted : Assignment.Admissible (names h) e)
    (left : Lookup e i x) (right : Lookup e j y) :
    (Positive (names h) (chart selector) (atom 0 i j) e ↔ x = y) ∧
    (Negative (names h) (chart selector) (atom 0 i j) e ↔ x ≠ y) :=
  realized admitted (BoolSigns.eqRealized left right)

theorem membership (admitted : Assignment.Admissible (names h) e)
    (left : Lookup e i x) (right : Lookup e j y) :
    (Positive (names h) (chart selector) (atom 1 i j) e ↔ Names.mem x y) ∧
    (Negative (names h) (chart selector) (atom 1 i j) e ↔ ¬ Names.mem x y) :=
  realized admitted (BoolSigns.memRealized left right)

def answersF (h c e : Term n) (p : Form n) : Form n :=
  .and (.iff (positiveF selector h c e) p) (.iff (negF selector h c e) (.neg p))

theorem equalityPA (h e i j x y : Term n) :
    Proof [] (.imp (assignedF h e) (.imp (lookupF e i x) (.imp (lookupF e j y)
      (answersF h (atomT 0 i j) e (.eq x y))))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [answersF,sat,sat_assigned,sat_lookup,sat_and,sat_iff,
    sat_positive,sat_neg,val_atom]
  exact fun admitted left right => equality admitted left right

theorem membershipPA (h e i j x y : Term n) :
    Proof [] (.imp (assignedF h e) (.imp (lookupF e i x) (.imp (lookupF e j y)
      (answersF h (atomT 1 i j) e (Names.Code.memF x y))))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [answersF,sat,sat_assigned,sat_lookup,sat_and,sat_iff,
    sat_positive,sat_neg,val_atom,Names.Code.sat_mem]
  exact fun admitted left right => membership admitted left right

theorem excludePA (h c e : Term n) :
    Proof [] (.imp (assignedF h e)
      (.imp (positiveF selector h c e) (.neg (negF selector h c e)))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat,sat_assigned,sat_positive,sat_neg]
  exact fun admitted positive negative => exclude admitted positive negative

theorem mpPA (h a c : Term n) :
    Proof [] (.imp (validF selector h a)
      (.imp (validF selector h (atomT 3 a c)) (validF selector h c))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat,sat_valid,val_atom]
  exact fun minor major => mp minor major

#print axioms realized
#print axioms equalityPA
#print axioms membershipPA
#print axioms excludePA
#print axioms mpPA
end LTF.RULES.SelfInner
