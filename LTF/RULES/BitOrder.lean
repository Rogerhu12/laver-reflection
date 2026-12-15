import LTF.H6.Domain

/-! Numeric monotonicity of binary-set inclusion in arbitrary PA
models. The comparison uses definable induction over an internal
binary prefix, so it also applies to nonstandard finite codes. -/
namespace LTF.RULES.BitOrder
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {s t i n : M}

private theorem belowOne {a : M} (small : lt a (num 1)) : a = num 0 := by
  rw [numeral 0] at small
  exact (lt_succ.mp small).resolve_left (not_lt_zero a)

private theorem belowTwo {a : M} (small : lt a (num 2)) :
    a = num 0 ∨ a = num 1 := by
  rw [numeral 1] at small
  rcases lt_succ.mp small with lower | equal
  · exact .inl (belowOne lower)
  · exact .inr equal

/-- Quotient and remainder are obtained by ordinary internal PA
induction, with an arbitrary positive divisor. -/
theorem division (b n : M) (positive : lt (num 0) b) :
    ∃ q r, lt r b ∧ n = add (mul b q) r := by
  let R := fun n : M => ∃ q r, lt r b ∧ n = add (mul b q) r
  have defined : Definable R := by
    unfold R
    definable
  apply induction_on n defined
  · exact ⟨num 0,num 0,positive,by rw [mul_zero,zero_add]⟩
  · intro n previous
    obtain ⟨q,r,small,equal⟩ := previous
    rcases succ_le_of_lt small with lower | top
    · exact ⟨q,S r,lower,by rw [equal,add_succ]⟩
    · refine ⟨S q,num 0,positive,?_⟩
      rw [equal,← add_succ,top,mul_succ,add_zero]

theorem digitTotal (s i : M) :
    Comprehension.Digit s i (num 0) ∨ Comprehension.Digit s i (num 1) := by
  obtain ⟨q,r,small,equal⟩ := division (pow (num 2) i) s (two_pow_pos i)
  obtain ⟨a,b,two,quotient⟩ := division (num 2) q zero_lt_two
  rcases belowTwo two with zero | one
  · subst b
    exact .inl ⟨a,r,small,by rwa [quotient] at equal⟩
  · subst b
    exact .inr ⟨a,r,small,by rwa [quotient] at equal⟩

theorem digitOne (hit : bit s i) : Comprehension.Digit s i (num 1) := by
  obtain ⟨q,_,r,small,equal⟩ := hit
  exact ⟨q,r,small,equal⟩

theorem shiftBit (lower : lt i n) :
    bit (add (pow (num 2) n) s) i ↔ bit s i := by
  constructor
  · intro hit
    rcases digitTotal s i with zero | one
    · exact (Comprehension.digit_zero (Comprehension.keep lower zero) hit).elim
    · exact Comprehension.digit_one one
  · exact fun hit => Comprehension.digit_one
      (Comprehension.keep lower (digitOne hit))

theorem noBit (small : lt s (pow (num 2) i)) : ¬ bit s i := by
  rintro ⟨q,_,r,_,equal⟩
  have high : le (pow (num 2) i) s := by
    rw [equal]
    exact le_trans (le_mul_of_pos_right _ (zero_lt_succ (mul (num 2) q)))
      (le_add_right (pair i q) r)
  exact not_lt_of_le high small

theorem topBit (small : lt s (pow (num 2) n)) :
    bit (add (pow (num 2) n) s) n := by
  apply Comprehension.digit_one
  exact ⟨num 0,s,small,by rw [mul_zero,zero_add,mul_one]⟩

private theorem difference {a b : M} (ordered : le a b) :
    ∃ d, b = add a d := by
  rcases ordered with lower | equal
  · obtain ⟨d,eq⟩ := lt_iff_add.mp lower
    exact ⟨S d,eq⟩
  · exact ⟨num 0,by rw [← equal,add_zero]⟩

theorem decompose (small : lt s (pow (num 2) (S n))) :
    lt s (pow (num 2) n) ∨
      ∃ u, lt u (pow (num 2) n) ∧ s = add (pow (num 2) n) u := by
  by_cases lower : lt s (pow (num 2) n)
  · exact .inl lower
  obtain ⟨u,equal⟩ := difference (le_of_not_lt lower)
  refine .inr ⟨u,?_,equal⟩
  apply Classical.byContradiction
  intro outside
  have large := add_le_add_left (le_of_not_lt outside) (pow (num 2) n)
  rw [two_pow_succ,equal] at small
  exact not_lt_of_le large small

/-- Inclusion of all lower bits compares the actual arithmetic codes.
No extensionality or least-code assumption is needed. -/
theorem bounded (n : M) :
    ∀ s t, lt s (pow (num 2) n) → lt t (pow (num 2) n) →
      (∀ i, lt i n → bit s i → bit t i) → le s t := by
  let R := fun n : M => ∀ s t,
    lt s (pow (num 2) n) → lt t (pow (num 2) n) →
      (∀ i, lt i n → bit s i → bit t i) → le s t
  have defined : Definable R := by
    unfold R le bit pair S
    definable
  apply induction_on n defined
  · intro s t small _ _
    rw [pow_zero] at small
    have zero := belowOne small
    rw [zero]
    exact zero_le t
  · intro n previous s t smallS smallT included
    rcases decompose smallS with lowerS | ⟨u,lowerU,equalS⟩
    · rcases decompose smallT with lowerT | ⟨v,lowerV,equalT⟩
      · exact previous s t lowerS lowerT
          (fun i low hit => included i (lt_trans low (lt_succ_self n)) hit)
      · rw [equalT]
        exact le_trans (.inl lowerS) (le_add_right (pow (num 2) n) v)
    · subst s
      rcases decompose smallT with lowerT | ⟨v,lowerV,equalT⟩
      · exact (noBit lowerT
          (included n (lt_succ_self n) (topBit lowerU))).elim
      · subst t
        apply add_le_add_left
        exact previous u v lowerU lowerV (fun i low hit =>
          (shiftBit (s := v) low).mp
            (included i (lt_trans low (lt_succ_self n))
              ((shiftBit (s := u) low).mpr hit)))

theorem subset (included : ∀ i, bit s i → bit t i) : le s t := by
  have first : lt s (pow (num 2) (add s t)) :=
    lt_of_lt_of_le (lt_two_pow_self s) (pow_le_pow_two (le_add_right s t))
  have second : lt t (pow (num 2) (add s t)) :=
    lt_of_lt_of_le (lt_two_pow_self t) (pow_le_pow_two (le_add_left s t))
  exact bounded (add s t) s t first second (fun i _ => included i)

theorem strictSubset (included : ∀ i, bit s i → bit t i)
    (hit : bit t i) (missing : ¬ bit s i) : lt s t := by
  rcases subset included with lower | equal
  · exact lower
  · exact (missing (equal.symm ▸ hit)).elim

theorem extensional (matching : ∀ i, bit s i ↔ bit t i) : s = t :=
  le_antisymm (subset (fun i => (matching i).mp))
    (subset (fun i => (matching i).mpr))

#print axioms division
#print axioms bounded
#print axioms subset
#print axioms strictSubset
#print axioms extensional
end LTF.RULES.BitOrder
