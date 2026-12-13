import LTF.A.Interpret
import LTF.A.Length
import LTF.A.TermUnique
import LTF.A.TruthPA

/-!
# Assignment codes of arbitrary internal length

Every nonzero element of a PA model has a head and a strictly smaller tail.
Internal induction therefore gives an exact endpoint for every code, including
codes which have no standard finite list of entries.
-/

namespace LTF.H
open LTF.A.Model
open Laver.Arith (Term)

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

/-- All three arguments may vary in the same definable predicate. -/
theorem dp_drops {a i b : (Fin n → M) → M} (ha : DT a) (hi : DT i) (hb : DT b) :
    DP (fun e => Drops (a e) (i e) (b e)) := by
  obtain ⟨l,u⟩ := ha
  obtain ⟨r,v⟩ := hi
  obtain ⟨s,w⟩ := hb
  refine ⟨l ++ (r ++ s), fun ρ h => ?_⟩
  obtain ⟨t,ht⟩ := u ρ h.left
  obtain ⟨j,hj⟩ := v ρ h.right.left
  obtain ⟨z,hz⟩ := w ρ h.right.right
  refine ⟨A.Outer.suffix t j z, fun e => ?_⟩
  rw [sat_suffix, ht, hj, hz]

private theorem parity (a : M) :
    ∃ t, a = mul (num 2) t ∨ a = S (mul (num 2) t) := by
  apply induction_on (P := fun x => ∃ t, x = mul (num 2) t ∨ x = S (mul (num 2) t))
    a (by unfold S; definable)
  · exact ⟨num 0, .inl (mul_zero _).symm⟩
  · rintro x ⟨t,h|h⟩
    · exact ⟨t, .inr (congrArg S h)⟩
    · refine ⟨S t, .inl ?_⟩
      rw [h, two_mul, two_mul, succ_add, add_succ]

theorem zero_or_pair (a : M) : a = num 0 ∨ ∃ x y, a = pair x y := by
  apply strong_induction_on (P := fun z => z = num 0 ∨ ∃ x y, z = pair x y)
    a (by unfold pair S; definable)
  intro z ih
  obtain ⟨t,h|h⟩ := parity z
  · rcases zero_le t with ht|ht
    · have hz : lt t z := by rw [h, two_mul]; exact lt_add_of_pos_right _ ht
      rcases ih t hz with e | ⟨x,y,e⟩
      · rw [e] at ht
        exact False.elim (lt_irrefl _ ht)
      · refine .inr ⟨S x,y,?_⟩
        rw [h, e, pair, pair, pow_succ, mul_comm _ (num 2), mul_assoc]
    · exact .inl (by rw [h, ← ht, mul_zero])
  · exact .inr ⟨num 0,t,by rw [h, pair, pow_zero, one_mul]⟩

theorem length_exists (a : M) : ∃ l, Drops a l (num 0) := by
  apply strong_induction_on (P := fun z => ∃ l, Drops z l (num 0)) a
  · unfold Definable
    apply dp_ex
    apply dp_drops <;> definable
  · intro z ih
    rcases zero_or_pair z with rfl | ⟨x,y,rfl⟩
    · exact ⟨num 0, drops_start _⟩
    obtain ⟨l,hl⟩ := ih y (snd_lt_pair x y)
    exact ⟨S l, drops_next x hl⟩

variable {a l j v s : M}

/-- No drop goes strictly past the empty suffix. -/
theorem drop_le {b : M} (h : Drops a l (num 0)) (d : Drops a j b) : le j l := by
  have dp := drops_def a
  suffices f : ∀ t, Drops a j t → le j l from f b d
  apply induction_on (P := fun i => ∀ t, Drops a i t → le i l) j
    (by unfold le; definable)
  · exact fun _ _ => zero_le _
  · intro i ih t ht
    obtain ⟨x,_,_,_,_,hx⟩ := drops_pair.mp ht
    rcases ih _ hx with hil | rfl
    · exact succ_le_of_lt hil
    · have hp := pair_pos x t
      rw [drops_unique hx h] at hp
      exact False.elim (lt_irrefl _ hp)

theorem length_unique (h : Drops a l (num 0)) (k : Drops a j (num 0)) : l = j :=
  le_antisymm (drop_le k h) (drop_le h k)

theorem index_lt (h : Drops a l (num 0)) (d : Drops a j (pair v s)) : lt j l := by
  rcases drop_le h d with hj|rfl
  · exact hj
  · have hp := pair_pos v s
    rw [drops_unique d h] at hp
    exact False.elim (lt_irrefl _ hp)

theorem sat_endDrop (e : Fin n → M) (a l : Term n) :
    sat e (A.Outer.endDrop a l) ↔ Drops (val e a) (val e l) (num 0) := by
  rw [A.Outer.endDrop, A.Outer.Length.lastDrop, sat_sub, ← A.Bd.out_toFm, ← bv, bv_drop]
  rfl

theorem sat_len (e : Fin n → M) (a l : Term n) :
    sat e (A.Outer.len a l) ↔ Drops (val e a) (val e l) (num 0) := by
  simp only [A.Outer.len, sat_ex, sat_and, sat, sat_endDrop, val_lift,
    A.Outer.consT, Laver.Arith.next, val]
  change ((¬ (val e a = num 0 ∧ val e l = num 0)) →
    ∃ x y z, val e a = pair x y ∧ val e l = S z ∧ Drops y z (num 0)) ↔ _
  constructor
  · intro h
    by_cases h₀ : val e a = num 0 ∧ val e l = num 0
    · rw [h₀.1, h₀.2]
      exact drops_start _
    obtain ⟨x,y,z,hx,hz,d⟩ := h h₀
    rw [hx,hz]
    exact drops_next _ d
  · intro d h
    rcases zero_or_pair (val e a) with h₀ | ⟨x,y,hp⟩
    · rw [h₀] at d
      exact False.elim (h ⟨h₀, length_unique d (drops_start _)⟩)
    obtain ⟨z,hz⟩ := length_exists y
    rw [hp] at d
    exact ⟨x,y,z,hp,length_unique d (drops_next x hz),hz⟩

end LTF.H
