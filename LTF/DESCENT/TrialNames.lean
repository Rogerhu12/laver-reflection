import LTF.H6.Assignment
import LTF.LA2.Checker
import LTF.A.DefTerm

/-! Internal addresses and the update relation shared between the
logical observations and their realization on finite assignment graphs. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model
open LTF.H6.Assignment (Change dpLookup)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]

/-- Only tag zero is reserved for logical witnesses. Tags one through
four remain free for the common shift, orbit, cuts and graph names. -/
def fresh (a : M) := pair (num 0) (S a)

theorem freshNe {tag : Nat} (h : tag ≠ 0) (a i : M) : fresh a ≠ pair (num tag) i :=
  fun eq => h (num_inj.mp (pair_inj eq).1.symm)

theorem defaultBelow (a : M) : lt (num 1) (fresh a) := by
  rw [numeral 0]
  exact lt_of_le_of_lt (succ_le_of_lt (zero_lt_succ a)) (snd_lt_pair ..)

def Binder (q : M) := ∃ i c, q = quant i c

theorem changeDef : Definable₄ (Change (M := M)) := by
  unfold Definable₄ Change
  apply dp_and
  · apply dpLookup <;> definable
  apply dp_all
  apply dp_imp
  · apply dp_not
    apply dp_eq <;> definable
  apply dp_all
  apply dp_imp <;> apply dpLookup <;> definable

end LTF.DESCENT.Trial
