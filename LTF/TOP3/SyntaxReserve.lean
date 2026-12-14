import LTF.TOP3.SyntaxEnvelope
import LTF.TOP3.SyntaxPolarity

/-! Reserve the original height for the age comparisons and for the
syntax above them. There are no changes to the 323 extra positions. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
open Wire (plusMono succMono)
variable {M : Type} [Ops M] [IsPA M] {x y z n o k r m d q : M}

open LTF.I.References (Checked)

theorem towerShift (x n : M) : le (tower x) (tower (add x n)) := by
  let P := fun n => ∀ u, tower (add x n) = u → le (tower x) u
  have f := towerDef (M := M)
  have h : Definable P := by
    unfold Definable P le
    repeat' first
      | apply app₂ f
      | apply dp_imp
      | apply dp_all
      | apply dp_or
      | apply dp_lt
      | apply dp_eq
      | apply dt_add
      | apply dt_var
      | apply dt_const
  suffices P n from this _ rfl
  apply induction_on _ h
  · intro u e
    rw [← e,add_zero]
    exact le_refl _
  intro i prior u e
  rw [← e,add_succ]
  exact le_trans (prior _ rfl) (le_of_lt (higher _))

theorem towerMono (h : le x y) : le (tower x) (tower y) := by
  rcases h with h|rfl
  · obtain ⟨n,rfl⟩ := lt_iff_add.mp h
    exact towerShift ..
  exact le_refl _

def triple (x : M) := add (add x x) x

private theorem triplePow (n : M) :
    le (triple (add (num 4) n)) (pow (num 2) (add (num 4) n)) := by
  let P := fun i : M => le (triple (add (num 4) i)) (pow (num 2) (add (num 4) i))
  have h : Definable P := by unfold P triple le; definable
  suffices P n from this
  apply induction_on _ h
  · unfold P triple
    rw [add_zero,← num_add,← num_add,← num_pow]
    exact le_of_lt (num_lt.mpr (by decide))
  intro i previous
  let a := add (num 4) i
  have low : le (num 3) a :=
    le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 4))) (le_add_right ..)
  have f : le (num 3) (pow (num 2) a) :=
    le_trans low (le_of_lt (lt_two_pow_self _))
  have e : triple (S a) = add (triple a) (num 3) := by
    rw [numeral 2,numeral 1,numeral 0]
    simp only [triple,succ_add,add_succ,add_zero]
  unfold P
  rw [add_succ,e,two_pow_succ]
  exact plusMono previous f

theorem tripleBound (h : le (num 4) x) : le (triple x) (pow (num 2) x) := by
  rcases h with h|rfl
  · obtain ⟨k,rfl⟩ := lt_iff_add.mp h
    exact triplePow _
  simpa only [add_zero] using triplePow (num 0 : M)

noncomputable abbrev limit (d : M) := tower (add (peak d) (peak d))

theorem limitLow (ok : Checked d q) : le (pow (num 2) (limit d)) d := by
  have a := peakLow ok
  rw [rise] at a
  exact a

theorem reserveHeight (ok : Checked d q) (h : le (num 9) (peak d)) :
    le (add (S (S (S (add (limit d) (limit d))))) (S (peak d))) (add d (num 323)) := by
  have base : le (peak d) (limit d) :=
    le_trans (le_add_right ..) (towerLow _)
  have four : le (num 4) (limit d) :=
    le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 9))) (le_trans h base)
  have a := le_trans (add_le_add_left base (add (limit d) (limit d)))
    (le_trans (tripleBound four) (limitLow ok))
  have t := plusMono a (le_of_lt (num_lt.mpr (by decide : 4 < 323)))
  rw [numeral 3,numeral 2,numeral 1,numeral 0,add_succ,add_succ,add_succ,add_succ,add_zero] at t
  rw [add_succ,succ_add,succ_add,succ_add]
  exact t

theorem fitsTime (ok : Checked d q) (h : le (num 9) (peak d)) (e : m = add (peak d) (peak d))
    (a : le n (count m)) (b : le o (count m)) (c : le k (count m)) :
    le (add n (payment o k (count m))) d := by
  obtain ⟨t,r,low⟩ := room h e a b c
  have c₁ := le_trans low (towerShift _ (S (peak d)))
  rw [r] at c₁
  have f : tower m = limit d := by rw [e] <;> rfl
  rw [f] at c₁
  have l := le_trans c₁ (le_trans (le_of_lt (lt_two_pow_self _)) (limitLow ok))
  exact le_trans (le_of_lt (lt_trans (lt_succ_self _) (lt_trans (lt_succ_self _)
    (lt_succ_self _)))) l

#print axioms reserveHeight
#print axioms fitsTime
end LTF.TOP3.Command.Syntax
