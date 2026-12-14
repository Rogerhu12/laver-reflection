import LTF.RULES.SelfLogicCode
import LTF.H6.FreeAtoms

/-! The new reading retains the actual equality and membership
relations on admissible assignments. More generally, it agrees with
every formula already realized by the old signed diagrams. -/
namespace LTF.RULES.SelfLogic
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names selector)
open Choice (chart atomT val_atom lookupF sat_lookup assignedF sat_assigned)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {h c e i j x y : M} {P : Prop}

theorem realized (admitted : Assignment.Admissible (names h) e)
    (source : BoolSigns.Realizes (names h) (chart selector) e c P) :
    (Positive h c e ↔ P) ∧ (Negative h c e ↔ ¬ P) := by
  have old := Free.realized source
  have yes : P → Positive h c e := fun hp => ofOriginal (old.1.mpr hp)
  have no : ¬ P → Negative h c e := fun hp => ofOriginalNegative (old.2.mpr hp)
  exact ⟨⟨fun positive => Classical.byContradiction
      (fun notP => exclude admitted positive (no notP)),yes⟩,
    ⟨fun negative hp => exclude admitted (yes hp) negative,no⟩⟩

theorem equality (admitted : Assignment.Admissible (names h) e)
    (left : Lookup e i x) (right : Lookup e j y) :
    (Positive h (atom 0 i j) e ↔ x = y) ∧
    (Negative h (atom 0 i j) e ↔ x ≠ y) :=
  realized admitted (BoolSigns.eqRealized left right)

theorem membership (admitted : Assignment.Admissible (names h) e)
    (left : Lookup e i x) (right : Lookup e j y) :
    (Positive h (atom 1 i j) e ↔ Names.mem x y) ∧
    (Negative h (atom 1 i j) e ↔ ¬ Names.mem x y) :=
  realized admitted (BoolSigns.memRealized left right)

def answersF (h c e : Term n) (p : Form n) : Form n :=
  .and (.iff (positiveF h c e) p) (.iff (negF h c e) (.neg p))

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

#print axioms realized
#print axioms equalityPA
#print axioms membershipPA
end LTF.RULES.SelfLogic
