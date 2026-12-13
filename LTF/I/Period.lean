import LT.LTForm

/-! The cyclic formulation uses a disagreement at a pair of columns.
The equivalence below holds for each valid certificate in the standard
natural numbers. It does not supply an internal PA derivation. -/
namespace LTF.I.Period
open Laver Laver.Certificate Laver.Arith
open Laver.Arith.Term (var num add mul pow)
variable {n : Nat}

/-- The two equations test equality modulo d for the bounded shift.
Disjunction is encoded as implication from the negation of its first case. -/
def Mismatch (d c j : Nat) : Prop :=
  ∃ b, b < d ∧ ∃ t, t < d ∧ ∃ x, x < d ∧ ∃ y, y < d ∧
    (¬ b + j = t → b + j = d + t) ∧ Cell d c 1 b x ∧ Cell d c 1 t y ∧ ¬ x = y

/-- The four fresh slots are y, x, t, b, in order from zero. -/
def mismatchF (d c j : Term n) : BForm n :=
  let d' := d.lift.lift.lift.lift
  let R := cellF d' c.lift.lift.lift.lift (num 1)
  let sum := add (var 3) j.lift.lift.lift.lift
  let wrap := BForm.imp (.neg (.eq sum (var 2))) (.eq sum (add d' (var 2)))
  let body := BForm.and wrap (.and (R (var 3) (var 1))
    (.and (R (var 2) (var 0)) (.neg (.eq (var 1) (var 0)))))
  .ex d (.ex d.lift (.ex d.lift.lift (.ex d.lift.lift.lift body)))

def cyclicF (k s c : Term n) : BForm n :=
  let d := pow (num 2) s
  let h := pow (num 2) k
  let shifts := BForm.all h (.imp (.lt (num 0) (var 0)) (mismatchF d.lift c.lift (var 0)))
  .and (.lt (num 0) s) (.and (.lt c (pow (add d (num 1)) (mul d d)))
    (.and (validF d c) (.and (.neg (.lt d h)) shifts)))

def cyclicMatrix : BForm 3 := cyclicF (var 2) (var 1) (var 0)
def cyclicSigma : Form 1 := .ex (.ex cyclicMatrix.toForm)
def cyclicSentence : Form 0 := .all cyclicSigma

theorem mismatchF_eval (ρ : Env n) (d c j : Term n) :
    (mismatchF d c j).eval ρ ↔ Mismatch (d.eval ρ) (c.eval ρ) (j.eval ρ) := by
  simp only [mismatchF, BForm.eval, cellF_eval, Term.eval_lift, Term.eval, Mismatch]
  rfl

/-- A zero in the row restarts it. In the other direction the first
column of the comparison can always be chosen to be zero. -/
theorem mismatch_iff {s c j : Nat} (hs : 0 < s) (hv : Valid (2^s) c) (hj : j < 2^s) :
    Mismatch (2^s) c j ↔ ¬ Cell (2^s) c 1 j 0 := by
  have h1 : 1 < 2^s := Nat.one_lt_two_pow (by omega)
  rw [cell_iff, valid_unique hs hv h1 hj]
  constructor
  · rintro ⟨b,hb,t,ht,x,_,y,_,e,u,v,ne⟩ zero
    rw [cell_iff, valid_unique hs hv h1 hb] at u
    rw [cell_iff, valid_unique hs hv h1 ht] at v
    have repeatRow : table s 1 (b+j) = table s 1 b := by
      rw [Nat.add_comm]
      exact restart (Nat.mod_lt 1 (Nat.two_pow_pos s)) zero b
    have agree : table s 1 t = table s 1 b := by
      by_cases eq : b+j = t
      · rw [eq] at repeatRow
        exact repeatRow
      · rw [e eq, Nat.add_comm (2^s) t, ← table_mod_right s 1 (t+2^s),
          Nat.add_mod_right, table_mod_right] at repeatRow
        exact repeatRow
    exact ne (u.symm.trans (agree.symm.trans v))
  · intro ne
    refine ⟨0, Nat.two_pow_pos _, j, hj, 0, Nat.two_pow_pos _, table s 1 j, table_lt _ _ _,
      fun he => False.elim (he (Nat.zero_add _)), ?_, ?_, Ne.symm ne⟩
    · rw [cell_iff, valid_unique hs hv h1 (Nat.two_pow_pos _), table_col_zero]
    · rw [cell_iff, valid_unique hs hv h1 hj]

theorem cyclicF_eval (ρ : Env n) (k s c : Term n) :
    (cyclicF k s c).eval ρ ↔ Cert (k.eval ρ) (s.eval ρ) (c.eval ρ) := by
  simp only [cyclicF, BForm.eval, validF_eval, mismatchF_eval, Term.eval_lift, Term.eval, Cert]
  constructor
  · rintro ⟨hs, hc, hv, hh, shifts⟩
    exact ⟨hs, hc, hv, hh, fun j hj hp =>
      (mismatch_iff hs hv (Nat.lt_of_lt_of_le hj (Nat.le_of_not_gt hh))).mp (shifts j hj hp)⟩
  · rintro ⟨hs, hc, hv, hh, first⟩
    exact ⟨hs, hc, hv, hh, fun j hj hp =>
      (mismatch_iff hs hv (Nat.lt_of_lt_of_le hj (Nat.le_of_not_gt hh))).mpr (first j hj hp)⟩

theorem matrix_iff (ρ : Env 3) : cyclicMatrix.eval ρ ↔ matrix.eval ρ :=
  (cyclicF_eval ρ (var 2) (var 1) (var 0)).trans (certF_eval ρ _ _ _).symm

theorem sigma_iff (ρ : Env 1) : cyclicSigma.eval ρ ↔ sigma.eval ρ := by
  simp only [cyclicSigma, sigma, Form.eval_ex, BForm.toForm_correct, matrix_iff]

theorem sentence_iff : cyclicSentence.eval empty ↔ ltSentence.eval empty := by
  rw [cyclicSentence, ltSentence, Form.eval, Form.eval]
  exact forall_congr' fun k => sigma_iff (push k empty)

theorem cyclicSentence_correct : cyclicSentence.eval empty ↔ Laver.LT :=
  sentence_iff.trans ltSentence_correct

end LTF.I.Period
