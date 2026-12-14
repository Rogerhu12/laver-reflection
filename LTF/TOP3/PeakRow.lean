import LTF.TOP3.PeakHalf

/-! The first half contains an explicit row fixing the whole lower
cut and sending its endpoint to the last unsaturated coordinate. -/
namespace LTF.TOP3.Command.Peak
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table val2_spec val2_pow)
open LTF.E.Coded.PAQuery.Table (Tail tail_lt tail_bound tail_exists)
variable {M : Type} [Ops M] [IsPA M] {V U p t : M}

theorem linear (T : Table (S V) t) (b : Tail V p U) (x : M)
    (pos : lt (num 0) x) (bound : le x (pow (num 2) U)) :
    T.star p x = add p x := by
  let P := fun i => lt (num 0) i → le i (pow (num 2) U) → T.star p i = add p i
  have d : Definable P := by
    unfold Definable P le
    apply dp_imp
    · definable
    apply dp_imp
    · definable
    exact app₂ (R := fun i u => T.star p i = u)
      (f := fun σ : Fin 1 → M => σ 0) (g := fun σ => add p (σ 0))
      (T.defrow p) (dt_var 0) (dt_add (dt_const p) (dt_var 0))
  suffices P x from this pos bound
  apply induction_on x d
  · exact fun h => (lt_irrefl _ h).elim
  intro i ih _ low
  have u := add_le_add_left low p
  unfold Tail at b
  rw [b,add_succ] at u
  have h := lt_of_le_of_lt u (pow_lt_pow_two (lt_succ_self V))
  rcases zero_le i with r | r
  · have hit := ih r (le_trans (le_of_lt (lt_succ_self _)) low)
    have z := interior T (show Tail V p U from b) (lt_add_of_pos_right p r)
      (lt_of_lt_of_le (lt_succ_self _) u)
    have a := T.restart (add p i) p z (num 1)
    change T.star (add p i) (S p) = _ at a
    rw [T.step,hit,a,T.first h,add_succ]
  rw [← r,add_zero] at h
  rw [← r,show S (num 0 : M) = num 1 from (numeral 0).symm,T.first h] <;> rfl

theorem row (T : Table (S V) t) (h : le U V) :
    ∃ p, Row T U p ∧ T.action p U = V := by
  obtain ⟨p,b⟩ := tail_exists h
  have k := le_trans h (le_of_lt (lt_succ_self V))
  refine ⟨p,⟨lt_trans (tail_lt b) (pow_lt_pow_two (lt_succ_self V)),
    (T.fixed_iff k).mpr ((val2_spec k p).mpr (multiple b))⟩,?_⟩
  have e : T.star p (pow (num 2) U) = pow (num 2) V :=
    (linear T b _ (two_pow_pos _) (le_refl _)).trans b
  unfold Table.action
  rw [e,val2_pow (le_of_lt (lt_succ_self V))]

theorem last {s : M} (T : Table s t) (h : lt U s) :
    ∃ p, Row T U p ∧ S (T.action p U) = s := by
  obtain ⟨V,rfl⟩ := pos_is_succ (lt_of_le_of_lt (zero_le _) h)
  obtain ⟨p,a,b⟩ := row T (lt_succ.mp h)
  exact ⟨p,a,congrArg S b⟩

#print axioms last
end LTF.TOP3.Command.Peak
