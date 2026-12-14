import LTF.C.FastAlpha

/-! Normalization depends only on free coordinates. Capture-avoiding
replacement is interpreted by updating the coordinate environment. -/
namespace LTF.C.Hilbert.FastAlpha
open Formula

private theorem congrFormula (f : Formula → Formula → Formula)
    {p q r s : Formula} (a : p = q) (b : r = s) : f p r = f q s := by
  cases a
  cases b
  rfl

/-- Environments agreeing on the free names of a formula have the same
normalization, including when binders shadow their entries. -/
theorem norm_congr (p : Formula) (n : Nat) (ρ σ : Nat → Nat)
    (h : ∀ i, p.occurs i = true → ρ i = σ i) :
    norm n ρ p = norm n σ p := by
  induction p generalizing n ρ σ with
  | eq i j | mem i j =>
    have a : ρ i = σ i := h i (by simp [Formula.occurs])
    have b : ρ j = σ j := h j (by simp [Formula.occurs])
    simp only [norm,a,b]
  | neg p ih =>
    exact congrArg Formula.neg (ih n ρ σ h)
  | imp p q ih jh =>
    have hp : ∀ i, p.occurs i = true → ρ i = σ i := by
      intro i hi
      exact h i (by simp [Formula.occurs,hi])
    have hq : ∀ i, q.occurs i = true → ρ i = σ i := by
      intro i hi
      exact h i (by simp [Formula.occurs,hi])
    exact congrFormula Formula.imp (ih n ρ σ hp) (jh n ρ σ hq)
  | all k p ih =>
    change Formula.all n (norm (n+1) (fun i => if i = k then n else ρ i) p) =
      Formula.all n (norm (n+1) (fun i => if i = k then n else σ i) p)
    apply congrArg (Formula.all n)
    apply ih
    intro i hi
    by_cases e : i = k
    · simp [e]
    · have hf : (Formula.all k p).occurs i = true := by
        simp [Formula.occurs,e,hi]
      simp [e,h i hf]

/-- The exact environment equation for a permitted replacement.
No bound or freshness requirement is imposed on the normalization name. -/
theorem norm_change (p : Formula) (n : Nat) (ρ : Nat → Nat) (x y : Nat)
    (h : p.allowed x y = true) :
    norm n ρ (p.change x y) =
      norm n (fun i => if i = x then ρ y else ρ i) p := by
  induction p generalizing n ρ with
  | eq i j | mem i j =>
    by_cases a : i = x <;> by_cases b : j = x <;>
      simp [Formula.change,norm,a,b]
  | neg p ih =>
    exact congrArg Formula.neg (ih n ρ h)
  | imp p q ih jh =>
    have hs : p.allowed x y = true ∧ q.allowed x y = true :=
      Bool.and_eq_true_iff.mp h
    exact congrFormula Formula.imp (ih n ρ hs.1) (jh n ρ hs.2)
  | all k p ih =>
    by_cases kx : k = x
    · subst k
      simp only [Formula.change,if_pos rfl]
      change Formula.all n (norm (n+1) (fun i => if i = x then n else ρ i) p) =
        Formula.all n (norm (n+1)
          (fun i => if i = x then n else if i = x then ρ y else ρ i) p)
      apply congrArg (Formula.all n)
      apply norm_congr
      intro i hi
      by_cases ix : i = x <;> simp [ix]
    · have hs :
          (k != y || !p.occurs x) = true ∧ p.allowed x y = true := by
        simpa [Formula.allowed,kx] using h
      simp only [Formula.change,if_neg kx]
      change Formula.all n
          (norm (n+1) (fun i => if i = k then n else ρ i) (p.change x y)) =
        Formula.all n (norm (n+1)
          (fun i => if i = k then n else if i = x then ρ y else ρ i) p)
      apply congrArg (Formula.all n)
      apply Eq.trans (ih (n+1) (fun i => if i = k then n else ρ i) hs.2)
      apply norm_congr
      intro i hi
      by_cases ix : i = x
      · subst i
        by_cases yk : y = k
        · have absent : p.occurs x = false := by
            simpa [yk] using hs.1
          simp [absent] at hi
        · simp [Ne.symm kx,yk]
      · simp [ix]

#print axioms norm_congr
#print axioms norm_change
end LTF.C.Hilbert.FastAlpha
