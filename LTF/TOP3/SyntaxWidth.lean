import LTF.TOP3.SyntaxTower

/-! A bound for the full internal formula tree. The existing depth
charges both subtrees of an implication. Each child lies below the
preceding power, so one induction bounds their total contribution. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Wire (succMono plusMono)
variable {M : Type} [Ops M] [IsPA M] {a b n q : M}

def width (n : M) := mul (num 3) (pow (num 2) n)

theorem widthNext (n : M) : width (S n) = add (width n) (width n) := by
  rw [width,width,two_pow_succ,mul_add]

private theorem dup (n : M) : S (S (add n n)) = add (S n) (S n) := by
  rw [add_succ,succ_add]

private theorem widen (n : M) : le (S (S (depth n))) (add (S (depth n)) (S (depth n))) := by
  rw [← dup]
  exact succMono (succMono (le_add_right _ _))

private theorem extend (n : M) (h : le (S (S (depth a))) (width n)) :
    le (S (S (S (S (depth a))))) (width (S n)) := by
  have z := plusMono h h
  rw [← dup] at z
  rw [widthNext]
  exact le_trans (succMono (succMono (widen a))) z

private theorem binary (n : M) (f : le (S (S (depth a))) (width n))
    (g : le (S (S (depth b))) (width n)) :
    le (S (S (depth (arrow a b)))) (width (S n)) := by
  have l := plusMono f g
  rw [depthImp,widthNext]
  rw [add_succ,add_succ,succ_add,succ_add] at l
  exact l

private def Limit (n : M) :=
  ∀ q y v, tower (S n) = v → y = depth q → lt q v → le (S (S y)) (width n)

private theorem expressed : Definable (Limit (M := M)) := by
  have f := towerDef (M := M)
  have g := depthDef (M := M)
  unfold Definable Limit le width S
  repeat' first
    | apply app₂ f
    | apply app₂ g
    | apply dp_all
    | apply dp_imp
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_mul
    | apply dt_pow
    | apply dt_add
    | apply dt_var
    | apply dt_const

private theorem floor (n : M) : le (S (S (num 1))) (width n) := by
  rw [← numeral 1,← numeral 2]
  exact le_mul_of_pos_right _ (two_pow_pos _)

theorem size (h : lt q (tower (S n))) : le (S (S (depth q))) (width n) := by
  suffices Limit n from this q _ _ rfl rfl h
  apply induction_on n expressed
  · intro a y v e z low
    rw [← e,rise,start,pow_zero,numeral 0] at low
    have k := le_trans (depthLow a) (succMono (lt_succ.mp low))
    rw [← numeral 0] at k
    rw [z]
    exact le_trans (succMono (succMono k)) (floor _)
  intro m ih c y v e z low
  rw [← e] at low
  rw [z]
  by_cases p : Height.Nonleaf c
  · rcases p with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨i,a,rfl⟩
    · rw [depthNeg]
      exact le_trans (le_of_lt (lt_succ_self _))
        (extend m (ih _ _ _ rfl rfl (smallerNeg low)))
    · obtain ⟨s,t⟩ := smallerArrow low
      exact binary m (ih _ _ _ rfl rfl s) (ih _ _ _ rfl rfl t)
    rw [depthAll]
    exact extend m (ih _ _ _ rfl rfl (smallerAll low))
  rw [depthLeaf p]
  exact floor _

#print axioms size
end LTF.TOP3.Command.Syntax
