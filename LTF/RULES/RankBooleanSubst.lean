import LTF.RULES.RankBoolean
import LTF.RULES.RawSafe

/-! Genuine safe raw substitution preserves the Boolean closure of
a structural-degree family, even when the whole formula lies above
the family's boundary. All induction is over the internal source code. -/
namespace LTF.RULES.RankBoolean
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open LTF.LA2.Checker (Safe Subst)
variable {M : Type} [Ops M] [IsPA M]
variable {bound c d x y : M}

private theorem safeDefined (x y : M) : Definable (Safe x y) := by
  unfold Definable Safe
  apply app₂ (RawRec.runDef (M := M) B.Raw.safe)
  · exact dt_pair (dt_const x) (dt_pair (dt_const y) (dt_var 0))
  · exact dt_const (num 1)

/-- This uses the actual raw substitution graph and safety test.
The upper Boolean code may change in magnitude. -/
theorem substitution (member : Hull bound c) (safe : Safe x y c)
    (sub : Subst x y c d) : Hull bound d := by
  let R := fun a => Hull bound a → ∀ d,
    Safe x y a → Subst x y a d → Hull bound d
  have dp : Definable R := by
    unfold Definable R
    apply dp_imp
    · exact app₁ (defined bound) (dt_var 0)
    apply dp_all
    apply dp_imp
    · exact app₁ (safeDefined x y) (dt_var 1)
    apply dp_imp
    · exact app₂ (CodeMap.substDefined x y) (dt_var 1) (dt_var 0)
    exact app₁ (defined bound) (dt_var 0)
  suffices R c from this member d safe sub
  apply strong_induction_on c dp
  intro a ih covered d safe sub
  obtain ⟨t,hit,closed⟩ := covered
  rcases closed a hit with family | ⟨b,eq,child⟩ | ⟨b,c,eq,left,right⟩
  · exact base (family.substitution safe sub)
  · subst a
    obtain ⟨u,childSub,rfl⟩ := RawTree.substNeg sub
    exact negate (ih b (Choice.negSmall b) ⟨t,child,closed⟩ u
      (RawTree.safeNeg safe) childSub)
  · subst a
    obtain ⟨u,v,leftSub,rightSub,rfl⟩ := RawTree.substImp sub
    have children := RawTree.safeImp safe
    exact imply
      (ih b (Choice.leftSmall 3 b c) ⟨t,left,closed⟩ u children.1 leftSub)
      (ih c (Choice.rightSmall 3 b c) ⟨t,right,closed⟩ v children.2 rightSub)

#print axioms substitution
end LTF.RULES.RankBoolean
