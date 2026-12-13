import LTF.A.Interpret
import LTF.A.TruthPA

/-! Reuse the ground syntactic check in the model when both terms are
computed under other binders, with no restriction on those parameters. -/
namespace LTF.I
open LTF.A LTF.A.Model

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

set_option maxHeartbeats 1000000 in
theorem formBlock (e : Fin n → M) (b l : Tm n) (p : Block 1)
    (hb : tv e b = num p.code) (hl : tv e l = num 1) : bv e (formG b l) := by
  have h := sound (Outer.form_code 1 p) (M := M) Fin.elim0
  rw [Outer.formed, Outer.bin, sat_sub, Outer.syntaxTest, ← Bd.out_toFm] at h
  let ρ : Fin 2 → M := fun i => val Fin.elim0 (Outer.two (.num p.code) (.num 1) i)
  change bv ρ (formG (.var 0) (.var 1)) at h
  have h₀ : ρ 0 = num p.code := rfl
  have h₁ : ρ 1 = num 1 := rfl
  simp only [formG, Formation.recognizedG, Formation.closedG, Formation.termStepG,
    Formation.bdStepG, bv_all, bv_ex, bv_conj, bv_imp, bv_or, bv_mark, bv_eq, bv_lt,
    tv_wk, tv_succ, tv_pow, tv_node, tv_add, tv_pair, tv_var, tv_num, tv_zero, hb, hl,
    h₀, h₁] at h ⊢
  exact h

end LTF.I
