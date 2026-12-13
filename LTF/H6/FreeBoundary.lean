import LTF.H6.FreeGen
import LTF.H6.FreeLogic
import LTF.H6.FreePersistent

/-! Closure of identity under two uses of MP and generalization. An
unrecognized code can occur inside this tautology, but neither the
code nor its universal closure can be forced on its own. -/
namespace LTF.H6.Free
open Laver.Arith
open LTF.A.Model
open Choice (atomT chart)
open Tower (names selector)
open Diagonal (atom)

variable {M : Type} [Ops M] [IsPA M] {n : Nat} {h e : M}

theorem generalIdentity (i a : M) :
    Valid (names h) (chart selector) (atom 4 i (atom 3 a a)) := by
  apply gen i
  have step : Valid (names h) (chart selector)
      (atom 3 (atom 3 a (atom 3 a a)) (atom 3 a a)) :=
    mp (K a (atom 3 a a)) (Srule a (atom 3 a a) a)
  exact mp (K a a) step

private theorem noZero {D : M → Prop} {W : Choice.Choices M} {b p s : M}
    (m : Mask D W b p s) (e : M) (P : Prop) : ¬ Forces p s (num 0) e P := by
  have bad : ∀ u v : M, num 0 ≠ pair u v :=
    by
      intro u v eq
      have z := pair_pos u v
      rw [← eq] at z
      exact not_lt_zero _ z
  have none : mark p (num 0) e ∨ mark s (num 0) e → False := by
    intro hit
    obtain ⟨i,j,u|u|u⟩ := m.leaf _ _ hit
    · exact bad _ _ u
    · exact bad _ _ u
    · exact bad _ _ u
  obtain ⟨t,g⟩ := complete m (num 0) e
  have law : Legal p s (num 0) e t (¬ P) :=
    ⟨fun _ u => (bad _ _ u).elim,fun _ _ u => (bad _ _ u).elim,
     fun k => (none (.inl k)).elim,fun k => (none (.inr k)).elim⟩
  obtain ⟨z,f,_,top⟩ := advance g law
  intro k
  have eq := (k z f).symm.trans top
  have np : ¬ P := fun x => eq.mp x x
  exact np (eq.mpr np)

theorem noZeroAll (i : M) :
    ¬ Positive (names h) (chart selector) (atom 4 i (num 0)) e ∧
    ¬ Negative (names h) (chart selector) (atom 4 i (num 0)) e := by
  constructor
  · intro pos
    let x := Names.ord (num 0) (num 0 : M)
    obtain ⟨v,k⟩ := Choice.nextExists e i x
    obtain ⟨p,s,m,g⟩ := positiveInstance pos (Names.finite_dom (num 0) h) k (num 0)
    exact noZero m v True g
  · intro neg
    obtain ⟨_,_,_,v,_,child⟩ := selectorCounter neg
    obtain ⟨p,s,m,g⟩ := child (num 0)
    exact noZero m v False g

theorem identityPA (h i a : Term n) :
    Proof [] (validF selector h (atomT 4 i (atomT 3 a a))) := by
  apply I.consequence
  intro N o pa ρ _
  rw [sat_valid,Choice.val_atom,Choice.val_atom]
  exact generalIdentity _ _

theorem noZeroAllPA (h i e : Term n) :
    Proof [] (.and (.neg (positiveF selector h (atomT 4 i (.num 0)) e))
      (.neg (negF selector h (atomT 4 i (.num 0)) e))) := by
  apply I.consequence
  intro N o pa ρ _
  rw [sat_and,sat,sat,sat_positive,sat_neg,Choice.val_atom]
  exact noZeroAll _

#print axioms identityPA
#print axioms noZeroAllPA
end LTF.H6.Free
