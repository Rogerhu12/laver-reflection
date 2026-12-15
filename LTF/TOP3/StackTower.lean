import LTF.TOP3.StackBlank
import LTF.TOP3.SyntaxTower

/-! One more guard costs one more exponential. The height of
the tower and the number of guards are internal PA elements. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

open Syntax (tower towerDef rise)

def RoomAt (K i : M) :=
  ∀ t n a b, tower t = a → tower (add t (S i)) = b →
    le (S (S (S n))) a → le b K → Ready K (S i) n

theorem roomDef (K : M) : Definable (RoomAt K) := by
  have f := towerDef (M := M)
  unfold Definable RoomAt le S
  repeat' first
    | apply app₂ f
    | apply app₂ (readyDef K)
    | apply dp_all
    | apply dp_imp
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem roomAt (K i : M) : RoomAt K i := by
  apply induction_on i (roomDef K)
  · rintro t n a b rfl rfl small big
    rw [add_succ,add_zero,rise] at big
    exact first (le_trans (pow_le_pow_two small) big)
  rintro j ih t n a b rfl rfl small big
  apply later
  have l : lt (S n) (tower t) := lt_of_lt_of_le
    (lt_trans (lt_succ_self _) (lt_succ_self _)) small
  have q : le (S (S (S (reserve n (num 0))))) (tower (S t)) := by
    rw [exactGuard,rise]
    exact succ_le_of_lt (pow_lt_pow_two l)
  refine ih (S t) _ _ _ rfl rfl q ?_
  rw [succ_add,← add_succ]
  exact big

theorem available (a : le (S (S (S n))) (tower t)) (b : le (tower (add t (S i))) K) :
    Ready K (S i) n := roomAt K i t n _ _ rfl rfl a b

theorem path (r : Ready K i n) :
    ∃ x y : Point K i, Blank K i x.val ∧ (frame K i).Step n x y := by
  obtain ⟨x,y,b,a,w,t⟩ := r
  exact ⟨⟨x,a⟩,⟨y,w⟩,b,t⟩

#print axioms available
#print axioms path
end LTF.TOP3.Command.Age.Stack
