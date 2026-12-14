import LTF.E.Domain

/-! Division and periods for definable functions in arbitrary PA models.
Only the graph of the function must be definable. The equalities used
in the induction steps are justified by preservation of collisions. -/

namespace LTF.E.Coded.PAQuery
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

theorem divide (x b : M) (hb : lt (num 0) b) :
    ∃ u r, lt r b ∧ x = add r (mul b u) := by
  apply induction_on (P := fun z => ∃ u r, lt r b ∧ z = add r (mul b u)) x (by definable)
  · exact ⟨num 0,num 0,hb, by rw [mul_zero,add_zero]⟩
  · rintro z ⟨u,r,hr,e⟩
    rcases succ_le_of_lt hr with h | h
    · exact ⟨u,S r,h,by rw [e,succ_add]⟩
    · refine ⟨S u,num 0,hb,?_⟩
      rw [e, ← succ_add, h, zero_add, mul_succ, add_comm]

private theorem parity (x : M) :
    (∃ q, x = mul (num 2) q) ∨ (∃ q, x = S (mul (num 2) q)) := by
  obtain ⟨u,r,hr,e⟩ := divide x (num 2) zero_lt_two
  rw [numeral 1] at hr
  rcases lt_succ.mp hr with h | h
  · rw [numeral 0] at h
    rcases lt_succ.mp h with h | h
    · exact False.elim (not_lt_zero r h)
    · exact .inl ⟨u,by rw [e,h,zero_add]⟩
  · exact .inr ⟨u,by rw [e,h,numeral 0,succ_add,zero_add]⟩

theorem split_half {r z : M} (h : ∃ u, z = mul (pow (num 2) r) u) :
    (∃ t, z = mul (pow (num 2) (S r)) t) ∨
    (∃ t, z = add (mul (pow (num 2) (S r)) t) (pow (num 2) r)) := by
  obtain ⟨u,e⟩ := h
  rcases parity u with ⟨t,f⟩ | ⟨t,f⟩
  · exact .inl ⟨t,by rw [e,f,pow_succ,mul_assoc]⟩
  · exact .inr ⟨t,by rw [e,f,mul_succ,pow_succ,mul_assoc]⟩

private theorem even_factor {x y z : M} (h : mul x y = mul (num 2) z) :
    (∃ q, x = mul (num 2) q) ∨ (∃ q, y = mul (num 2) q) := by
  rcases parity x with e | ⟨u,e⟩
  · exact .inl e
  rcases parity y with f | ⟨v,f⟩
  · exact .inr f
  have bad := oddEven (add (mul u y) v) z
  apply False.elim
  apply bad
  rw [← h, e, succ_mul, mul_assoc, mul_add, f, add_succ]

private theorem factor_one {x y : M} (h : mul x y = num 1) : x = num 1 := by
  have z : lt (num 0) (mul x y) := by rw [h]; exact zero_lt_one
  have hx : lt (num 0) x := by
    rcases zero_le x with p | e
    · exact p
    · rw [← e,zero_mul] at z
      exact False.elim (lt_irrefl _ z)
  have hy : lt (num 0) y := by
    rcases zero_le y with p | e
    · exact p
    · rw [← e,mul_zero] at z
      exact False.elim (lt_irrefl _ z)
  have b := le_mul_of_pos_right x hy
  rw [h] at b
  exact le_antisymm b (by rw [numeral 0]; exact succ_le_of_lt hx)

theorem divisor_pow {p u s : M} (h : mul p u = pow (num 2) s) :
    ∃ j, le j s ∧ p = pow (num 2) j := by
  let P (t : M) := ∀ a b, mul a b = pow (num 2) t →
    ∃ j, le j t ∧ a = pow (num 2) j
  have d : Definable P := by unfold P le; definable
  have base : P (num 0) := by
    intro a b e
    rw [pow_zero] at e
    exact ⟨num 0,le_refl _,by rw [pow_zero]; exact factor_one e⟩
  have step (t : M) (ih : P t) : P (S t) := by
    intro a b e
    rw [pow_succ,mul_comm (pow (num 2) t)] at e
    rcases even_factor e with ⟨q,f⟩ | ⟨q,f⟩
    · rw [f,mul_assoc] at e
      obtain ⟨j,hj,eq⟩ := ih q b (mul_left_cancel zero_lt_two e)
      refine ⟨S j, succ_le_of_lt (lt_of_le_of_lt hj (lt_succ_self _)),?_⟩
      rw [f,eq,pow_succ,mul_comm]
    · rw [f,← mul_assoc,mul_comm a (num 2),mul_assoc] at e
      obtain ⟨j,hj,eq⟩ := ih a q (mul_left_cancel zero_lt_two e)
      exact ⟨j,le_of_lt (lt_of_le_of_lt hj (lt_succ_self _)),eq⟩
  exact induction_on s d base step p u h

theorem pow_multiple {s r : M} (h : le r s) :
    ∃ t, pow (num 2) s = mul (pow (num 2) r) t := by
  rcases h with h | h
  · obtain ⟨u,e⟩ := lt_iff_add.mp h
    exact ⟨pow (num 2) (S u),by rw [e,pow_add]⟩
  · exact ⟨num 1,by rw [mul_one,h]⟩

theorem short_divisor {p u s r : M} (h : mul p u = pow (num 2) s)
    (hp : le p (pow (num 2) r)) : ∃ t, pow (num 2) r = mul p t := by
  obtain ⟨j,_,e⟩ := divisor_pow h
  rw [e] at hp ⊢
  exact pow_multiple (le_of_not_lt (fun q => not_lt_of_le hp (pow_lt_pow_two q)))

/-- Least witnesses for predicates with a graph definable in the shared PA. -/
theorem least_hit {P : M → Prop} (d : Definable P) {b : M} (hit : P b) :
    ∃ p, P p ∧ ∀ i, lt i p → ¬ P i := by
  apply Classical.byContradiction
  intro no
  let Q (j : M) := ∀ i, lt i j → ¬ P i
  have e : Definable Q := by unfold Q; definable
  have h0 : Q (num 0) := fun i h => False.elim (not_lt_zero i h)
  have step (j : M) (ih : Q j) : Q (S j) := by
    intro i h
    rcases lt_succ.mp h with h | h
    · exact ih i h
    · rw [h]
      exact fun hj => no ⟨j,hj,ih⟩
  exact induction_on (S b) e h0 step b (lt_succ_self b) hit

omit [IsPA M] in
private theorem advance_def {R : M → M → Prop} (d : Definable₂ R) (x y : M) :
    Definable (fun i => ∀ z, R (add x i) z → R (add y i) z) := by definable

theorem advance (F : M → M) (d : Definable₂ (fun i u => F i = u))
    (step : ∀ x y, F x = F y → F (S x) = F (S y)) {x y : M}
    (eq : F x = F y) (c : M) : F (add x c) = F (add y c) := by
  let P (j : M) := ∀ z, F (add x j) = z → F (add y j) = z
  have dp : Definable P := advance_def d x y
  have base : P (num 0) := by
    intro z e
    rw [add_zero] at e ⊢
    exact eq.symm.trans e
  have inc (i : M) (ih : P i) : P (S i) := by
    intro z e
    rw [add_succ] at e ⊢
    exact (step _ _ (ih _ rfl)).trans e
  exact (induction_on c dp base inc _ rfl).symm

omit [IsPA M] in
private theorem hit_def {R : M → M → Prop} (d : Definable₂ R) :
    Definable (fun i => lt (num 0) i ∧ R i (num 0)) := by definable

omit [IsPA M] in
private theorem multiple_def {R : M → M → Prop} (d : Definable₂ R) (p : M) :
    Definable (fun i => R (mul p i) (num 0)) := by definable

private theorem least_period (F : M → M) (d : Definable₂ (fun i u => F i = u))
    (z : F (num 0) = num 0) (step : ∀ x y, F x = F y → F (S x) = F (S y))
    {p : M} (hp : lt (num 0) p) (e : F p = num 0)
    (least : ∀ i, lt i p → ¬ (lt (num 0) i ∧ F i = num 0)) :
    ∀ x, F x = num 0 ↔ ∃ t, x = mul p t := by
  have zero (t : M) : F (mul p t) = num 0 := by
    refine induction_on t (multiple_def d p) ?_ ?_
    · rw [mul_zero,z]
    · intro i ih
      have h := advance F d step (ih.trans z.symm) p
      rw [zero_add,e,← mul_succ] at h
      exact h
  intro x
  constructor
  · intro ex
    obtain ⟨t,r,hr,w⟩ := divide x p hp
    have h := advance F d step ((zero t).trans z.symm) r
    rw [zero_add,add_comm,← w,ex] at h
    rcases zero_le r with u | u
    · exact False.elim (least r hr ⟨u,h.symm⟩)
    · exact ⟨t,by rw [w,← u,zero_add]⟩
  · rintro ⟨t,rfl⟩
    exact zero t

theorem orbit (F : M → M) (d : Definable₂ (fun i u => F i = u)) {s : M}
    (z : F (num 0) = num 0) (fin : F (pow (num 2) s) = num 0)
    (step : ∀ x y, F x = F y → F (S x) = F (S y)) :
    ∃ j, le j s ∧ ∀ x, F x = num 0 ↔ ∃ t, x = mul (pow (num 2) j) t := by
  obtain ⟨p,⟨hp,e⟩,l⟩ := least_hit (hit_def d) (b := pow (num 2) s) ⟨two_pow_pos _,fin⟩
  have period := least_period F d z step hp e l
  obtain ⟨t,ht⟩ := (period _).mp fin
  obtain ⟨j,hj,q⟩ := divisor_pow ht.symm
  rw [q] at period
  exact ⟨j,hj,period⟩

omit [IsPA M] in
private theorem growth_def {R : M → M → Prop} (d : Definable₂ R) (a p : M) :
    Definable (fun i => lt (S i) p → ∀ y, R (S i) y → le (add a (S i)) y) := by
  unfold S le
  definable

private theorem growth_bound (F : M → M) (d : Definable₂ (fun i u => F i = u))
    {D p a : M} (ha : lt a D) (small : ∀ i, lt (F i) D)
    (lo : F (num 1) ≠ num 0 → lt a (F (num 1)))
    (rise : ∀ x, F (S x) ≠ num 0 → lt (F x) (F (S x)))
    (before : ∀ i, lt (num 0) i → lt i p → F i ≠ num 0) :
    le (add a p) D := by
  let P (i : M) := lt (S i) p → ∀ y, F (S i) = y → le (add a (S i)) y
  have dp : Definable P := growth_def d a p
  have base : P (num 0) := by
    intro h y e
    subst y
    rw [← numeral 0] at h ⊢
    exact succ_le_of_lt (lo (before _ zero_lt_one h))
  have inc (i : M) (ih : P i) : P (S i) := by
    intro h y e
    subst y
    have h' := ih (lt_trans (lt_succ_self _) h) _ rfl
    have grow := rise (S i) (before _ (zero_lt_succ _) h)
    rw [add_succ]
    exact succ_le_of_lt (lt_of_le_of_lt h' grow)
  have estimate : ∀ i, P i := fun i => induction_on i dp base inc
  rcases zero_or_succ p with h | ⟨j,h⟩
  · rw [h,add_zero]
    exact le_of_lt ha
  · rw [h,add_succ]
    rcases zero_or_succ j with e | ⟨i,e⟩
    · rw [e,add_zero]
      exact succ_le_of_lt ha
    · have hi : lt (S i) p := by rw [h,e]; exact lt_succ_self _
      rw [e]
      exact succ_le_of_lt (lt_of_le_of_lt (estimate i hi _ rfl) (small _))

theorem period_bound (F : M → M) (d : Definable₂ (fun i u => F i = u))
    {D p a : M} (ha : lt a D) (small : ∀ i, lt (F i) D)
    (first : F (num 1) = S a ∨ F (num 1) = num 0)
    (rise : ∀ x, F (S x) = num 0 ∨ lt (F x) (F (S x)))
    (before : ∀ i, lt (num 0) i → lt i p → F i ≠ num 0) :
    le (add a p) D := by
  refine growth_bound F d ha small ?_ ?_ before
  · intro ne
    rw [first.resolve_right ne]
    exact lt_succ_self _
  · exact fun x ne => (rise x).resolve_left ne

theorem no_early_multiple {x p : M} (hx : lt (num 0) x) (hp : lt x p) :
    ¬ ∃ t, x = mul p t := by
  rintro ⟨t,e⟩
  rcases zero_le t with h | h
  · rw [e] at hp
    exact not_lt_of_le (le_mul_of_pos_right p h) hp
  · rw [e,← h,mul_zero] at hx
    exact lt_irrefl _ hx

theorem short_orbit (F : M → M) (d : Definable₂ (fun i u => F i = u))
    {s a j : M} (ha : lt a (pow (num 2) s)) (_hj : le j s)
    (h : ∀ x, F x = num 0 ↔ ∃ t, x = mul (pow (num 2) j) t)
    (rise : ∀ x, F (S x) ≠ num 0 → lt (F x) (F (S x)))
    (lo : ∀ x, F x ≠ num 0 → lt a (F x))
    (hi : ∀ x, lt (F x) (pow (num 2) s)) :
    le (add a (pow (num 2) j)) (pow (num 2) s) :=
  growth_bound F d ha hi (lo _) rise
    (fun i hx hp e => no_early_multiple hx hp ((h i).mp e))

end LTF.E.Coded.PAQuery
