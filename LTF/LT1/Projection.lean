import LTF.LT1.Cyclic

/-! Adapted from LTF/E/PeriodModel.lean at 96b2720. The LT1 versions of the
table and visit proofs form a separate dependency of Geometry. They
can be replaced together once the E3 modules elaborate directly. -/

/-! Tail rows implement all the dyadic projections inside one certified
table. The index r and the ambient size s belong to the same PA model.
No sequence of codes for shorter tables is needed. -/
namespace LTF.LT1.Certified
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {R : Type} [Ops R] [IsPA R] {s M a b r i j x y : R}

def PowDiv (r x : R) := ∃ u, x = mul (pow (num 2) r) u

theorem PowDiv.down (hx : PowDiv r x) (hi : le i r) : PowDiv i x := by
  obtain ⟨u,e⟩ := hx
  obtain ⟨v,f⟩ := pow_multiple hi
  exact ⟨mul v u,by rw [e,f,mul_assoc]⟩

theorem pow_le_reflect (h : le (pow (num 2) i) (pow (num 2) j)) : le i j :=
  le_of_not_lt fun e => not_lt_of_le h (pow_lt_pow_two e)

theorem powDiv_pow : PowDiv i (pow (num 2) j) ↔ le i j := by
  refine ⟨?_,pow_multiple⟩
  rintro ⟨u,e⟩
  have pos := two_pow_pos j
  rw [e] at pos
  have up : lt (num 0) u := by
    rcases zero_le u with p | p
    · exact p
    · rw [← p,mul_zero] at pos
      exact (lt_irrefl _ pos).elim
  apply pow_le_reflect
  rw [e]
  exact le_mul_of_pos_right _ up

theorem powDiv_zero (r : R) : PowDiv r (num 0) :=
  ⟨num 0,(mul_zero _).symm⟩

theorem powDiv_base (x : R) : PowDiv (num 0) x :=
  ⟨x,by rw [pow_zero,one_mul]⟩

private theorem val_exists (s x : R) : ∃ y, le y s ∧
    (∀ r, le r s → (le r y ↔ PowDiv r x)) := by
  let P (j : R) := ∃ y, le y j ∧ ∀ r, le r j → (le r y ↔ PowDiv r x)
  have d : Definable P := by
    unfold Definable P le PowDiv
    definable
  have b : P (num 0) := by
    refine ⟨_,le_refl _,fun r h => iff_of_true h ((powDiv_base x).down h)⟩
  have k (j : R) (ih : P j) : P (S j) := by
    by_cases h : PowDiv (S j) x
    · exact ⟨_,le_refl _,fun r hr => iff_of_true hr (h.down hr)⟩
    obtain ⟨y,hy,e⟩ := ih
    refine ⟨y,le_trans hy (le_of_lt (lt_succ_self _)),fun r hr => ?_⟩
    rcases hr with a|a
    · exact e r (lt_succ.mp a)
    · subst r
      exact iff_of_false (fun f => not_lt_of_le (le_trans f hy) (lt_succ_self j)) h
  exact induction_on s d b k

noncomputable def val2 (s x : R) := Classical.choose (val_exists s x)

theorem val2_bound (s x : R) : le (val2 s x) s := (Classical.choose_spec (val_exists s x)).1

theorem val2_spec (hr : le r s) (x : R) : le r (val2 s x) ↔ PowDiv r x :=
  (Classical.choose_spec (val_exists s x)).2 r hr

theorem val2_pow (hi : le i s) : val2 s (pow (num 2) i) = i := by
  apply le_antisymm
  · exact powDiv_pow.mp ((val2_spec (val2_bound _ _) _).mp (le_refl _))
  · exact (val2_spec hi _).mpr (powDiv_pow.mpr (le_refl i))

namespace Table
variable (T : Table s M)

theorem deterministic (a i j : R) (e : T.star a i = T.star a j) :
    T.star a (S i) = T.star a (S j) := by
  rw [T.step, T.step a j, e]

theorem restart (a x : R) (h : T.star a x = num 0) (y : R) :
    T.star a (add x y) = T.star a y := by
  have p := advance (T.star a) (T.defrow a) (T.deterministic a)
    (h.trans (T.zero a).symm) y
  rwa [zero_add] at p

theorem ordinary_period (ha : lt a (pow (num 2) s)) :
    ∃ j, le j s ∧ (∀ x, T.star a x = num 0 ↔ PowDiv j x) ∧
      le (add a (pow (num 2) j)) (pow (num 2) s) := by
  obtain ⟨j,hj,e⟩ := orbit (T.star a) (T.defrow a) (s := s) (T.zero a)
    (T.period a) (T.deterministic a)
  refine ⟨j,hj,e,short_orbit (T.star a) (T.defrow a) ha hj e ?_ ?_ (T.star_lt a)⟩
  · intro x h
    rw [T.step] at h ⊢
    exact (T.rise (T.star_lt a x) (S a)).resolve_left h
  · intro x h
    exact (T.rise ha x).resolve_left h

/-- A tail of length 2^r starts at q. -/
def Tail (s q r : R) := add q (pow (num 2) r) = pow (num 2) s

variable {q : R}

theorem tail_exists (h : le r s) : ∃ q, Tail s q r := by
  rcases pow_le_pow_two h with e|e
  · obtain ⟨v,g⟩ := lt_iff_add.mp e
    exact ⟨S v,(add_comm ..).trans g.symm⟩
  · exact ⟨num 0,(zero_add _).trans e⟩

theorem tail_lt (h : Tail s q r) : lt q (pow (num 2) s) := by
  unfold Tail at h
  rw [← h]
  exact lt_add_of_pos_right q (two_pow_pos r)

theorem tail_bound (h : Tail s q r) : le r s := by
  apply pow_le_reflect
  unfold Tail at h
  rw [← h]
  exact le_add_left q (pow (num 2) r)

theorem tail_kill (h : Tail s q r) (lo : le q a) (hi : lt a (pow (num 2) s)) :
    T.star a (pow (num 2) r) = num 0 ∧ T.star a q = num 0 := by
  obtain ⟨j,_,e,b⟩ := T.ordinary_period hi
  have hle : le j r := by
    apply pow_le_reflect
    apply le_of_not_lt
    intro bad
    have k := lt_of_le_of_lt (add_le_add_right lo (pow (num 2) r))
      (add_lt_add_left bad a)
    rw [show add q (pow (num 2) r) = pow (num 2) s from h] at k
    exact not_lt_of_le b k
  have f := (e _).mpr (powDiv_pow.mpr hle)
  refine ⟨f,?_⟩
  have g := T.restart a _ f q
  rw [add_comm, show add q (pow (num 2) r) = pow (num 2) s from h, T.period] at g
  exact g.symm

/-- Before reaching zero the initial row of a dyadic tail simply
enumerates the remaining elements of the table. -/
theorem tail_linear (h : Tail s q r) (x : R) (hx : lt (num 0) x)
    (hx' : lt x (pow (num 2) r)) : T.star q x = add q x := by
  let P (n : R) := lt (num 0) n → lt n (pow (num 2) r) → T.star q n = add q n
  have d : Definable P := by
    unfold Definable P
    apply dp_imp
    · definable
    apply dp_imp
    · definable
    exact app₂ (R := fun i u => T.star q i = u) (T.defrow q)
       (dt_var 0) (dt_add (dt_const q) (dt_var 0))
  have b : P (num 0) := fun h₀ => (lt_irrefl _ h₀).elim
  have step (n : R) (ih : P n) : P (S n) := by
    intro _ hn
    have e := add_lt_add_left hn q
    rw [show add q (pow (num 2) r) = pow (num 2) s from h, add_succ] at e
    rcases zero_le n with pos|z
    · have v := ih pos (lt_trans (lt_succ_self n) hn)
      have f := (T.tail_kill h (le_add_right q n)
        (lt_trans (lt_succ_self _) e)).2
      have g := T.restart (add q n) q f (num 1)
      change T.star (add q n) (S q) = _ at g
      rw [T.step, v, g, T.first e, add_succ]
    · rw [← z, add_zero] at e
      rw [← z, show S (num 0 : R) = num 1 from (numeral 0).symm, T.first e] <;> rfl
  exact induction_on x d b step hx hx'

theorem tail_zero (h : Tail s q r) (x : R) :
    T.star q x = num 0 ↔ PowDiv r x := by
  obtain ⟨j,_,e,_⟩ := T.ordinary_period (tail_lt h)
  have jr : le j r :=
    powDiv_pow.mp ((e _).mp (T.tail_kill h (le_refl q) (tail_lt h)).1)
  rcases jr with bad | eq
  · have z := (e _).mpr (powDiv_pow.mpr (le_refl j))
    have pos := lt_of_lt_of_le (two_pow_pos j) (le_add_left q (pow (num 2) j))
    rw [T.tail_linear h _ (two_pow_pos j) (pow_lt_pow_two bad)] at z
    rw [z] at pos
    exact (lt_irrefl _ pos).elim
  · subst j
    exact e x

def projectedRow (q a x : R) := T.star q (T.star a x)

theorem projected_def (q a : R) :
    Definable₂ (fun x z => T.projectedRow q a x = z) := by
  have u := T.defrow q
  have v := T.defrow a
  have d : Definable₂ (fun x z => ∃ y, T.star a x = y ∧ T.star q y = z) := by
    unfold Definable₂
    apply dp_ex
    exact dp_and (app₂ (R := fun i z => T.star a i = z) v (dt_var 1) (dt_var 0))
      (app₂ (R := fun i z => T.star q i = z) u (dt_var 0) (dt_var 2))
  have eq : (fun x z => ∃ y, T.star a x = y ∧ T.star q y = z) =
      (fun x z => T.projectedRow q a x = z) := by
    funext x z
    apply propext
    constructor
    · rintro ⟨y,rfl,p⟩
      exact p
    · exact fun p => ⟨_,rfl,p⟩
  rwa [← eq]

theorem projected_step (q a i j : R) (e : T.projectedRow q a i = T.projectedRow q a j) :
    T.projectedRow q a (S i) = T.projectedRow q a (S j) := by
  unfold projectedRow at e ⊢
  rw [T.step a i, T.step a j, T.ld, T.ld q (T.star a j), e]

/-- Project the orbit of a row, without a table at the smaller size.
Left distributivity still makes equal states have equal successors. -/
theorem projected_period (hr : le r s) (a : R) :
    ∃ j, le j s ∧ ∀ x, PowDiv r (T.star a x) ↔ PowDiv j x := by
  obtain ⟨q,hq⟩ := tail_exists hr
  obtain ⟨j,hj,e⟩ := orbit (T.projectedRow q a) (T.projected_def q a)
    (s := s) (by rw [projectedRow,T.zero,T.zero]) (by rw [projectedRow,T.period,T.zero])
    (T.projected_step q a)
  exact ⟨j,hj,fun x => (T.tail_zero hq _).symm.trans (e x)⟩

noncomputable def action (a i : R) := val2 s (T.star a (pow (num 2) i))

theorem action_bound (a i : R) : le (T.action a i) s := val2_bound _ _

/-- The valuation of the image depends only on the valuation of the input. -/
theorem action_spec (a x : R) : val2 s (T.star a x) = T.action a (val2 s x) := by
  have agree (r : R) (hr : le r s) :
      le r (val2 s (T.star a x)) ↔ le r (T.action a (val2 s x)) := by
    obtain ⟨j,hj,z⟩ := T.projected_period hr a
    rw [action, val2_spec hr, val2_spec hr, z, z, powDiv_pow, val2_spec hj]
  exact le_antisymm ((agree _ (val2_bound _ _)).mp (le_refl _))
    ((agree _ (T.action_bound _ _)).mpr (le_refl _))

theorem act_ge (hi : le i s) (a : R) : le i (T.action a i) := by
  obtain ⟨q,hq⟩ := tail_exists hi
  apply (val2_spec hi _).mpr
  apply (T.tail_zero hq _).mp
  rw [T.ld, (T.tail_kill hq (le_refl q) (tail_lt hq)).1, T.zero]

theorem act_mono (h : le i j) : le (T.action a i) (T.action a j) := by
  have l := T.action_bound a i
  obtain ⟨b,_,e⟩ := T.projected_period l a
  have k := (val2_spec l (T.star a (pow (num 2) i))).mp (le_refl _)
  have hb := powDiv_pow.mp ((e _).mp k)
  exact (val2_spec l _).mpr ((e _).mpr (powDiv_pow.mpr (le_trans hb h)))

theorem action_full (h : le s i) (a : R) : T.action a i = s :=
  le_antisymm (T.action_bound _ _) (le_trans (T.act_ge (le_refl _) a) (T.act_mono h))

theorem act_intertwine (q p i : R) :
    T.action (T.star q p) (T.action q i) = T.action q (T.action p i) := by
  change T.action (T.star q p) (val2 s (T.star q (pow (num 2) i))) =
    T.action q (val2 s (T.star p (pow (num 2) i)))
  rw [← T.action_spec, ← T.action_spec, T.ld q p]

end Table
end LTF.LT1.Certified
