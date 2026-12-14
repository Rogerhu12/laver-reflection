import LTF.TOP3.GameLoop

/-!
# Arithmetic operations with a common reserve

The same bound works for all arguments in a given PA interval and
all proposed outputs. The latter are unrestricted. A reserve at the
next operation pays for all required calls of its predecessor.
-/
namespace LTF.TOP3.Signs
open LTF.A.Model
open LTF.B.ArithGraph
open Game
variable {M : Type} [Ops M] [IsPA M]

namespace Game

def Evaluates (g : Ternary) (op : M → M → M) (a k b : M) :=
  ∀ {m} (θ : Env M) (x y z : Fin m), θ x = beta a → θ y = beta k →
    Decides b θ (g x y z).body (θ z = beta (op a k))

def Through (g : Ternary) (op : M → M → M) (n : M) :=
  ∃ B, ∀ b, le B b → ∀ {a k}, le a n → le k n → Evaluates g op a k b

theorem Through.atArgs {g : Ternary} {op : M → M → M} (a k : M)
    (u : Through g op (add a k)) :
    ∃ B, ∀ b, le B b → Evaluates g op a k b := by
  obtain ⟨B,test⟩ := u
  exact ⟨B,fun b hb => test b hb (le_add_right _ _) (le_add_left _ _)⟩

theorem powBound {a i n : M} (ha : le a n) (hi : le i n) :
    le (pow a i) (pow (S n) n) := by
  have left : le (pow a i) (pow (S n) i) := by
    apply induction_on (P := fun j => le (pow a j) (pow (S n) j)) i
      (by unfold le S; definable)
    · rw [pow_zero,pow_zero]
      exact le_refl _
    · intro j ih
      rw [pow_succ,pow_succ]
      exact le_trans (mul_le_mul_right ih _)
        (mul_le_mul_left (le_trans ha (le_of_lt (lt_succ_self _))) _)
  apply le_trans left
  rcases hi with h|rfl
  · obtain ⟨j,e⟩ := lt_iff_add.mp h
    have q := le_mul_of_pos_right (pow (S n) i) (pow_pos (zero_lt_succ n) (S j))
    rw [← pow_add,← e] at q
    exact q
  · exact le_refl _

end Game

theorem additionThrough (n : M) : Through addition add n := by
  obtain ⟨B,res⟩ := reserve (add n n)
  refine ⟨B,?_⟩
  intro b hb a k ha hk
  have low (i) (hi : le i k) : le (add a i) (add n n) :=
    le_trans (add_le_add_right ha _) (add_le_add_left (le_trans hi hk) _)
  have first : Initial b a (add a) eq := by
    intro j θ x z hx
    apply (decidesEq b θ x z).change
    rw [hx,add_zero]
    exact eq_comm
  have step : Advances b a k (add a) (fun _ v w => successor v w) := by
    intro i _ j θ _ v w _ hv
    rw [add_succ]
    exact decidesSucc b θ v w hv
  intro m₀ θ x y z hx hy
  exact recursionTest (by unfold Definable₂; definable)
    (res.mono hb) (le_trans hk (le_add_right _ _)) low first step θ x y z hx hy

theorem multiplicationThrough (n : M) : Through multiplication mul n := by
  let m := add n (mul n n)
  obtain ⟨B,res⟩ := reserve m
  obtain ⟨C,prev⟩ := additionThrough m
  refine ⟨add B C,?_⟩
  intro b hb a k ha hk
  have t := res.mono (le_trans (le_add_right B C) hb)
  have p := prev b (le_trans (le_add_left B C) hb)
  have nm : le n m := le_add_right _ _
  have low (i) (hi : le i k) : le (mul a i) m :=
    le_trans (le_trans (mul_le_mul_right ha _) (mul_le_mul_left (le_trans hi hk) _))
      (le_add_left _ _)
  have first : Initial b a (mul a) (fun _ v => B.ArithGraph.numeral 0 v) := by
    intro j θ _ z _
    rw [mul_zero]
    exact decidesEmpty b t.1 θ z
  have step : Advances b a k (mul a) (fun u v w => addition v u w) := by
    intro i hi j θ x v w hx hv
    rw [mul_succ]
    exact p (low _ (le_of_lt hi)) (le_trans ha nm) θ v x w hv hx
  intro m₀ θ x y z hx hy
  exact recursionTest (by unfold Definable₂; definable)
    t (le_trans hk nm) low first step θ x y z hx hy

theorem exponentiationThrough (n : M) : Through exponentiation pow n := by
  let m := add n (pow (S n) n)
  obtain ⟨B,res⟩ := reserve m
  obtain ⟨C,prev⟩ := multiplicationThrough m
  refine ⟨add B C,?_⟩
  intro b hb a k ha hk
  have t := res.mono (le_trans (le_add_right B C) hb)
  have p := prev b (le_trans (le_add_left B C) hb)
  have nm : le n m := le_add_right _ _
  have low (i) (hi : le i k) : le (pow a i) m :=
    le_trans (powBound ha (le_trans hi hk)) (le_add_left _ _)
  have first : Initial b a (pow a) (fun _ v => B.ArithGraph.numeral 1 v) := by
    intro j θ _ z _
    rw [pow_zero]
    exact decidesOne b t.1 θ z
  have step : Advances b a k (pow a) (fun u v w => multiplication v u w) := by
    intro i hi j θ x v w hx hv
    rw [pow_succ]
    exact p (low _ (le_of_lt hi)) (le_trans ha nm) θ v x w hv hx
  intro m₀ θ x y z hx hy
  exact recursionTest (by unfold Definable₂; definable)
    t (le_trans hk nm) low first step θ x y z hx hy

theorem additionBudget (a k : M) :
    ∃ B, ∀ b, le B b → Evaluates addition add a k b :=
  Through.atArgs a k (additionThrough _)

theorem multiplicationBudget (a k : M) :
    ∃ B, ∀ b, le B b → Evaluates multiplication mul a k b :=
  Through.atArgs a k (multiplicationThrough _)

theorem exponentiationBudget (a k : M) :
    ∃ B, ∀ b, le B b → Evaluates exponentiation pow a k b :=
  Through.atArgs a k (exponentiationThrough _)

#print axioms additionBudget
#print axioms multiplicationBudget
#print axioms exponentiationBudget
end LTF.TOP3.Signs
