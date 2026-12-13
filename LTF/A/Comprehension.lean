import LTF.A.Definable
import LTF.A.Arithmetic

/-!
# Bounded binary comprehension in arbitrary models of PA

A strengthened invariant remembers the remainders witnessing both digits.
On appending a one at n, every old quotient gains an even increment, so
no global division algorithm or well-foundedness of the model is required.
The induction below is only over a definable predicate.
-/
namespace LTF.A.Model

variable {M : Type} [Ops M] [IsPA M]

namespace Comprehension

/-- A remainder certificate, with digit e at i. We use e = 0 and e = 1. -/
def Digit (s i e : M) : Prop :=
  ∃ q r, lt r (pow (num 2) i) ∧
    s = add (mul (pow (num 2) i) (add (mul (num 2) q) e)) r

def Built (P : M → Prop) (n : M) : Prop :=
  ∃ s, lt s (pow (num 2) n) ∧ ∀ i, lt i n →
    (P i → Digit s i (num 1)) ∧ (¬P i → Digit s i (num 0))

variable {s i n e : M}

theorem separate {b q t r w : M} (hq : lt q t) (hr : lt r b) :
    lt (add (mul b q) r) (add (mul b t) w) := by
  have hs := succ_le_of_lt hq
  apply lt_of_lt_of_le (add_lt_add_left hr (mul b q))
  rw [← mul_succ]
  exact le_trans (mul_le_mul_left hs b) (le_add_right _ _)

theorem quotient_unique {b q t r w : M} (hr : lt r b) (hw : lt w b)
    (h : add (mul b q) r = add (mul b t) w) : q = t := by
  rcases lt_trichotomy q t with l | e | g
  · have hh := separate (w:=w) l hr
    rw [h] at hh
    exact False.elim (lt_irrefl _ hh)
  · exact e
  · have hh := separate (w:=r) g hw
    rw [h] at hh
    exact False.elim (lt_irrefl _ hh)

theorem digit_one (h : Digit s i (num 1)) : bit s i := by
  obtain ⟨q,r,hr,he⟩ := h
  change s = add (pair i q) r at he
  have hq : lt q s := by
    rw [he]
    exact lt_of_lt_of_le (snd_lt_pair i q) (le_add_right _ _)
  exact ⟨q, lt_trans hq (lt_succ_self s), r, hr, he⟩

theorem digit_zero (h : Digit s i (num 0)) : ¬ bit s i := by
  obtain ⟨q,r,hr,he⟩ := h
  rw [add_zero] at he
  rintro ⟨t,_,w,hw,hb⟩
  unfold pair at hb
  exact oddEven t q (quotient_unique hw hr (hb.symm.trans he))

/-- Adding a higher power of 2 leaves a certified digit unchanged. -/
theorem keep (hi : lt i n) (h : Digit s i e) : Digit (add (pow (num 2) n) s) i e := by
  obtain ⟨d,rfl⟩ := lt_iff_add.mp hi
  obtain ⟨q,r,hr,rfl⟩ := h
  refine ⟨add (pow (num 2) d) q,r,hr,?_⟩
  rw [pow_add, pow_succ, mul_add (num 2) (pow (num 2) d) q,
    mul_comm (num 2) (pow (num 2) d), add_assoc _ (mul (num 2) q) e,
    mul_add (pow (num 2) i) (mul (pow (num 2) d) (num 2)), add_assoc]

theorem extend {P : M → Prop} (h : Built P n) : Built P (S n) := by
  obtain ⟨s,hs,hcode⟩ := h
  rw [Built, pow_succ, mul_two]
  by_cases b : P n
  · refine ⟨add (pow (num 2) n) s, add_lt_add_left hs _, ?_⟩
    intro i hi
    rcases lt_succ.mp hi with hi | rfl
    · exact ⟨fun p => keep hi ((hcode i hi).1 p), fun p => keep hi ((hcode i hi).2 p)⟩
    · refine ⟨fun _ => ⟨num 0,s,hs,?_⟩, fun h => False.elim (h b)⟩
      rw [mul_zero, zero_add, mul_one]
  · refine ⟨s,lt_of_lt_of_le hs (le_add_right _ _), ?_⟩
    intro i hi
    rcases lt_succ.mp hi with hi | rfl
    · exact hcode i hi
    · refine ⟨fun h => False.elim (b h),fun _ => ⟨num 0,s,hs,?_⟩⟩
      rw [mul_zero, zero_add, mul_zero, zero_add]

omit [IsPA M] in
theorem built_definable {P : M → Prop} (hP : Definable P) : Definable (Built P) := by
  unfold Built Digit
  definable

end Comprehension

/-- Finite-set comprehension on [0,n) for an arbitrary definable predicate.
Both n and the resulting bitset can be nonstandard. -/
theorem comprehension {P : M → Prop} (hP : Definable P) (n : M) :
    ∃ s, lt s (pow (num 2) n) ∧ ∀ i, lt i n → (bit s i ↔ P i) := by
  have b : Comprehension.Built P (num 0) :=
    ⟨num 0, two_pow_pos _, fun i h => False.elim (not_lt_zero i h)⟩
  obtain ⟨s,hs,h⟩ := induction_on n (Comprehension.built_definable hP) b
    (fun _ => Comprehension.extend)
  refine ⟨s,hs,fun i hi => ⟨?_,fun p => Comprehension.digit_one ((h i hi).1 p)⟩⟩
  exact fun hbit => Classical.byContradiction
    (fun p => Comprehension.digit_zero ((h i hi).2 p) hbit)

/-- Two-dimensional graph comprehension. Only points in the square are
specified, and no external enumeration of those points is needed. -/
theorem square {P : M → M → Prop} (hP : Definable₂ P) (B : M) :
    ∃ s, lt s (pow (num 2) (pair B B)) ∧
      ∀ c a, lt c B → lt a B → (mark s c a ↔ P c a) := by
  let Q := fun j : M => ∃ c a, pair c a = j ∧ P c a
  have hQ : Definable Q := by
    unfold Q pair S
    definable
  obtain ⟨s,hs,hm⟩ := comprehension hQ (pair B B)
  refine ⟨s,hs,fun c a hc ha => ?_⟩
  rw [mark, hm _ (pair_bound hc ha)]
  constructor
  · rintro ⟨x,y,he,hxy⟩
    obtain ⟨rfl,rfl⟩ := pair_inj he
    exact hxy
  · exact fun h => ⟨c,a,rfl,h⟩

end LTF.A.Model
