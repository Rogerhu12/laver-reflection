import LTF.RULES.CodeMap

/-! A definable partial function has bounded image on every internal
finite prefix. Totality outside its graph is unnecessary. -/
namespace LTF.RULES.CodeMap
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {R : M → M → Prop}

theorem partialBounded (defined : Definable₂ R)
    (unique : ∀ {a d c}, R a d → R a c → d = c) (n : M) :
    ∃ k, ∀ a d, lt a n → R a d → lt d k := by
  let P := fun n => ∃ k, ∀ a d, lt a n → R a d → lt d k
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply dp_lt <;> apply dt_var
    apply dp_imp
    · apply app₂ defined <;> apply dt_var
    apply dp_lt <;> apply dt_var
  apply induction_on n dp
  · exact ⟨num 0,fun a _ low _ => (not_lt_zero a low).elim⟩
  · intro n ih
    obtain ⟨k,old⟩ := ih
    by_cases output : ∃ d, R n d
    · obtain ⟨d,run⟩ := output
      refine ⟨S (add k d),?_⟩
      intro a c low step
      rcases lt_succ.mp low with previous | eq
      · exact lt_trans
          (lt_of_lt_of_le (old a c previous step) (le_add_right k d))
          (lt_succ_self _)
      · subst a
        rw [unique step run]
        exact lt_of_le_of_lt (le_add_left k d) (lt_succ_self _)
    · refine ⟨k,?_⟩
      intro a c low step
      rcases lt_succ.mp low with previous | eq
      · exact old a c previous step
      · subst a
        exact (output ⟨c,step⟩).elim

#print axioms partialBounded
end LTF.RULES.CodeMap
