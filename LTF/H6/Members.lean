import LTF.H6.Generalize
import LTF.H6.Scope

/-! A quantified member assertion with a real witness dependent on
the outer challenge. The member relation is Names.mem in every world.
The same selector is used by the positive and the negative binder. -/
namespace LTF.H6.Members
open Laver.Arith
open LTF.A.Model
open Tower (names selector)
open Choice (atomT negativeT negCode validF chart)
open Diagonal (atom)

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

def contains (i j : M) : M :=
  atom 4 j (negCode (atom 4 i (negCode (atom 1 j i))))

def containsT (i j : Term n) : Term n :=
  atomT 4 j (negativeT (atomT 4 i (negativeT (atomT 1 j i))))

/-- All labels can serve as members. At every challenge there is a
single pair of masks answering the whole positive binder, including
the simultaneously required negative witnesses for its children. -/
theorem allContained (h i j : M) (ne : j ≠ i) :
    Choice.Valid (names h) (chart selector) (contains i j) :=
  Tower.gen j (Scope.contained h i j ne)

theorem allContainedPA (h i j : Term n) :
    Proof [] (.imp (.neg (.eq j i)) (validF selector h (containsT i j))) := by
  apply I.consequence
  intro A o pa ρ _ ne
  rw [Choice.sat_valid]
  exact allContained (val ρ h) (val ρ i) (val ρ j) ne

/-- For each level the sentence ∀v₀ ∃v₁ (v₀ ∈ v₁) has a closed proof. -/
theorem sentencePA (h : Term n) :
    Proof [] (validF selector h (containsT (.num 1) (.num 0))) := by
  apply I.consequence
  intro A o pa ρ _
  rw [Choice.sat_valid]
  exact allContained (val ρ h) (num 1) (num 0)
    (fun e => Nat.zero_ne_one (num_inj.mp e))

#print axioms allContained
#print axioms allContainedPA
#print axioms sentencePA
end LTF.H6.Members