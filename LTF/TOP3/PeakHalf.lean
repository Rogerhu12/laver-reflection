import LTF.TOP3.OrbitRows

/-! A row strictly between the start of a dyadic interval and the
midpoint of the table returns to zero by the length of that interval.
The upper half is used as a projection inside the given table. -/
namespace LTF.TOP3.Command.Peak
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table PowDiv powDiv_pow val2_spec val2_pow)
open LTF.E.Coded.PAQuery.Table (Tail tail_lt tail_bound)
variable {M : Type} [Ops M] [IsPA M] {V U a p s t j r : M}

private theorem highZero (T : Table s t) (e : T.action j r = s) :
    T.star j (pow (num 2) r) = num 0 := by
  have d := (val2_spec (le_refl s) (T.star j (pow (num 2) r))).mp
    (show le s (T.action j r) from .inr e.symm)
  obtain ⟨k,h⟩ := d
  rcases zero_le k with l|l
  · have q := T.star_lt j (pow (num 2) r)
    rw [h] at q
    exact (not_lt_of_le (le_mul_of_pos_right _ l) q).elim
  rw [h,← l,mul_zero]

theorem multiple (b : Tail V p U) : PowDiv U p := by
  obtain ⟨i,h⟩ := powDiv_pow.mpr (tail_bound b)
  unfold Tail at b
  rcases zero_or_succ i with e|⟨k,rfl⟩
  · have q := two_pow_pos V
    rw [h,e,mul_zero] at q
    exact (lt_irrefl _ q).elim
  rw [h,mul_succ] at b
  exact ⟨k,add_right_cancel b⟩

private theorem shortPeriod (T : Table s t) (b : Tail s p U)
    (l : lt p a) (h : lt a (pow (num 2) s)) :
    ∃ d, lt d U ∧ T.action a d = s := by
  obtain ⟨d,_,z,k⟩ := T.ordinary_period h
  have low : lt d U := by
    apply Classical.byContradiction
    intro bad
    have f := lt_of_lt_of_le (add_lt_add_right l (pow (num 2) U))
      (add_le_add_left (pow_le_pow_two (le_of_not_lt bad)) a)
    unfold Tail at b
    rw [b] at f
    exact not_lt_of_le k f
  refine ⟨d,low,le_antisymm (T.action_bound _ _) ?_⟩
  apply (val2_spec (le_refl s) (T.star a (pow (num 2) d))).mpr
  rw [(z _).mpr (powDiv_pow.mpr (le_refl d))]
  exact ⟨num 0,(mul_zero _).symm⟩

theorem interior (T : Table (S V) t) (b : Tail V p U)
    (l : lt p a) (h : lt a (pow (num 2) V)) : T.star a p = num 0 := by
  let m := pow (num 2) V
  have cut : Tail (S V) m V := (two_pow_succ V).symm
  have top : Tail (S V) (add m p) U := by
    unfold Tail at b ⊢
    rw [add_assoc,b,two_pow_succ]
  have high : lt (add m p) (T.star m a) := by
    rw [T.tail_linear cut _ (lt_of_le_of_lt (zero_le _) l) h]
    exact add_lt_add_left l _
  obtain ⟨d,left,e⟩ := shortPeriod T top high (T.star_lt ..)
  have fixed := (T.fixed_iff (le_of_lt (lt_succ_self V)) (q := m)).mpr
    (.inr (val2_pow (le_of_lt (lt_succ_self V))).symm)
  have up : le V (T.action a d) := by
    apply le_of_not_lt
    intro bad
    have q := T.act_intertwine m a d
    rw [fixed _ (lt_of_lt_of_le left (tail_bound b)),e,fixed _ bad] at q
    rw [← q] at bad
    exact not_lt_of_le (le_of_lt (lt_succ_self V)) bad
  have full : T.action a U = S V := by
    rcases T.action_bound a d with k|k
    · exact le_antisymm (T.action_bound a U)
        (succ_le_of_lt (lt_of_le_of_lt up (T.act_strict k left)))
    · exact le_antisymm (T.action_bound a U)
        (le_trans (.inr k.symm) (T.act_mono (le_of_lt left)))
  obtain ⟨n,_,z,_⟩ := T.ordinary_period (lt_trans h (pow_lt_pow_two (lt_succ_self V)))
  exact (z p).mpr ((multiple b).down (powDiv_pow.mp ((z _).mp (highZero T full))))

#print axioms interior
end LTF.TOP3.Command.Peak
