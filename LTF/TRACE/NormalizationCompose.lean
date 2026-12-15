import LTF.TRACE.Normalization
import LTF.UG1.FixedCore

/-! Structural composition of normalization and relativization.
The first environment separates free coordinates from the names
introduced by its normalization. The second environment is arbitrary. -/
namespace LTF.C.Hilbert.FastAlpha
open Formula

private theorem congrFormula (f : Formula → Formula → Formula)
    {p q r s : Formula} (a : p = q) (b : r = s) : f p r = f q s := by
  cases a
  cases b
  rfl

/-- A second normalization absorbs the first one, provided its binder
names are disjoint from the first environment's free coordinates. -/
theorem norm_compose (p : Formula) (m n : Nat) (ρ σ : Nat → Nat)
    (h : ∀ i, p.occurs i = true → ρ i < m) :
    norm n σ (norm m ρ p) =
      norm n (fun i => σ (ρ i)) p := by
  induction p generalizing m n ρ σ with
  | eq i j | mem i j =>
    rfl
  | neg p ih =>
    exact congrArg Formula.neg (ih m n ρ σ h)
  | imp p q ih jh =>
    have hp : ∀ i, p.occurs i = true → ρ i < m := by
      intro i hi
      exact h i (by simp [Formula.occurs,hi])
    have hq : ∀ i, q.occurs i = true → ρ i < m := by
      intro i hi
      exact h i (by simp [Formula.occurs,hi])
    exact congrFormula Formula.imp (ih m n ρ σ hp) (jh m n ρ σ hq)
  | all k p ih =>
    let ρ' : Nat → Nat := fun i => if i = k then m else ρ i
    let σ' : Nat → Nat := fun j => if j = m then n else σ j
    have hb : ∀ i, p.occurs i = true → ρ' i < m+1 := by
      intro i hi
      by_cases e : i = k
      · simp [ρ',e]
      · have hf : (Formula.all k p).occurs i = true := by
          simp [Formula.occurs,e,hi]
        have b : ρ i < m := h i hf
        simp only [ρ',if_neg e]
        omega
    change
      Formula.all n (norm (n+1) σ' (norm (m+1) ρ' p)) =
        Formula.all n
          (norm (n+1) (fun i => if i = k then n else σ (ρ i)) p)
    apply congrArg (Formula.all n)
    refine (ih (m+1) (n+1) ρ' σ' hb).trans ?_
    apply norm_congr
    intro i hi
    by_cases e : i = k
    · simp [ρ',σ',e]
    · have hf : (Formula.all k p).occurs i = true := by
        simp [Formula.occurs,e,hi]
      have hm : ρ i ≠ m := Nat.ne_of_lt (h i hf)
      simp [ρ',σ',e,hm]

/-- A syntactic condition on binder names, independent of free names. -/
def avoidsBinder (v : Nat) : Formula → Bool
  | eq _ _ | mem _ _ => true
  | neg p => avoidsBinder v p
  | imp p q => avoidsBinder v p && avoidsBinder v q
  | all i p => i != v && avoidsBinder v p

/-- Normalization only introduces binder names at or above its base. -/
theorem avoidsBinder_norm (p : Formula) (n v : Nat) (ρ : Nat → Nat)
    (h : v < n) :
    avoidsBinder v (norm n ρ p) = true := by
  induction p generalizing n ρ with
  | eq i j | mem i j =>
    rfl
  | neg p ih =>
    exact ih n ρ h
  | imp p q ih jh =>
    change
      (avoidsBinder v (norm n ρ p) &&
        avoidsBinder v (norm n ρ q)) = true
    rw [ih n ρ h,jh n ρ h]
    rfl
  | all k p ih =>
    let τ : Nat → Nat := fun i => if i = k then n else ρ i
    change
      (n != v && avoidsBinder v (norm (n+1) τ p)) = true
    have nv : n ≠ v := Nat.ne_of_gt h
    have hp : avoidsBinder v (norm (n+1) τ p) = true :=
      ih (n+1) τ (by omega)
    simp [nv,hp]

/-- Free-variable replacement does not change any binder name. -/
theorem avoidsBinder_change (p : Formula) (v x y : Nat) :
    avoidsBinder v (p.change x y) = avoidsBinder v p := by
  induction p with
  | eq i j | mem i j =>
    rfl
  | neg p ih =>
    exact ih
  | imp p q ih jh =>
    simp only [Formula.change,avoidsBinder,ih,jh]
  | all k p ih =>
    by_cases e : k = x <;>
      simp [Formula.change,avoidsBinder,e,ih]

/-- Relativization keeps precisely the original binder names. -/
theorem avoidsBinder_rel (p : Formula) (v w : Nat) :
    avoidsBinder v (LTF.UG1.Fixed.Rel p w) =
      avoidsBinder v p := by
  induction p with
  | eq i j | mem i j =>
    rfl
  | neg p ih =>
    exact ih
  | imp p q ih jh =>
    simp only [LTF.UG1.Fixed.Rel,avoidsBinder,ih,jh]
  | all k p ih =>
    simp [LTF.UG1.Fixed.Rel,avoidsBinder,ih]

/-- A variable which is never bound is a permitted replacement target. -/
theorem allowed_of_avoidsBinder (p : Formula) (x y : Nat)
    (h : avoidsBinder y p = true) :
    p.allowed x y = true := by
  induction p with
  | eq i j | mem i j =>
    rfl
  | neg p ih =>
    exact ih h
  | imp p q ih jh =>
    have hs :
        avoidsBinder y p = true ∧ avoidsBinder y q = true :=
      Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ih hs.1,jh hs.2⟩
  | all k p ih =>
    have hs :
        (k != y) = true ∧ avoidsBinder y p = true :=
      Bool.and_eq_true_iff.mp h
    have hp : p.allowed x y = true := ih hs.2
    by_cases e : k = x
    · simp [Formula.allowed,e]
    · simp [Formula.allowed,e,hs.1,hp]

/-- Relativization commutes with normalization when the domain name
is never bound in the formula being relativized. -/
theorem norm_rel (p : Formula) (n : Nat) (ρ : Nat → Nat) (v : Nat)
    (h : avoidsBinder v p = true) :
    norm n ρ (LTF.UG1.Fixed.Rel p v) =
      LTF.UG1.Fixed.Rel (norm n ρ p) (ρ v) := by
  induction p generalizing n ρ with
  | eq i j | mem i j =>
    rfl
  | neg p ih =>
    exact congrArg Formula.neg (ih n ρ h)
  | imp p q ih jh =>
    have hs :
        avoidsBinder v p = true ∧ avoidsBinder v q = true :=
      Bool.and_eq_true_iff.mp h
    exact congrFormula Formula.imp (ih n ρ hs.1) (jh n ρ hs.2)
  | all k p ih =>
    have hs :
        (k != v) = true ∧ avoidsBinder v p = true :=
      Bool.and_eq_true_iff.mp h
    have vk : v ≠ k := by
      intro e
      have bad : (k != k) = true := by
        simpa only [e] using hs.1
      simp at bad
    let τ : Nat → Nat := fun i => if i = k then n else ρ i
    have tk : τ k = n := by simp [τ]
    have tv : τ v = ρ v := by simp [τ,vk]
    have hp :
        norm (n+1) τ (LTF.UG1.Fixed.Rel p v) =
          LTF.UG1.Fixed.Rel (norm (n+1) τ p) (τ v) :=
      ih (n+1) τ hs.2
    change
      Formula.all n
        (Formula.imp (Formula.mem (τ k) (τ v))
          (norm (n+1) τ (LTF.UG1.Fixed.Rel p v))) =
        Formula.all n
          (Formula.imp (Formula.mem n (ρ v))
            (LTF.UG1.Fixed.Rel (norm (n+1) τ p) (ρ v)))
    simp only [tk,tv,hp]

/-- Normalize an already normalized fixed formula after relativizing it.
Only the first normalization's free-coordinate bound is required. -/
theorem norm_rel_norm (p : Formula) (m n : Nat)
    (ρ σ : Nat → Nat) (v : Nat)
    (hv : v < m) (h : ∀ i, p.occurs i = true → ρ i < m) :
    norm n σ (LTF.UG1.Fixed.Rel (norm m ρ p) v) =
      LTF.UG1.Fixed.Rel (norm n (fun i => σ (ρ i)) p) (σ v) := by
  rw [norm_rel (norm m ρ p) n σ v
    (avoidsBinder_norm p m v ρ hv)]
  rw [norm_compose p m n ρ σ h]

#check norm_compose
#check norm_rel_norm
#print axioms norm_compose
#print axioms avoidsBinder_norm
#print axioms avoidsBinder_change
#print axioms avoidsBinder_rel
#print axioms allowed_of_avoidsBinder
#print axioms norm_rel
#print axioms norm_rel_norm

end LTF.C.Hilbert.FastAlpha
