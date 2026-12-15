import LTF.A.Comprehension

/-!
The independent checker uses positional digits, and two proofs need not
use the same base. The induction here is internal even when the source
length is nonstandard. No external list of its rows is used.
-/
namespace LTF.B.Recode
open LTF.A.Model
variable {M : Type} [Ops M]

def Dig (B c i v : M) : Prop :=
  lt v B ∧ ∃ q r, lt r (pow B i) ∧
    c = add (mul (pow B i) (add (mul B q) v)) r

variable [IsPA M] {B c i v x n : M}

theorem Dig.unique (h : Dig B c i v) (g : Dig B c i x) : v = x := by
  obtain ⟨hv,q,r,hr,e⟩ := h
  obtain ⟨hx,t,w,hw,f⟩ := g
  have hq := Comprehension.quotient_unique hr hw (e.symm.trans f)
  have qt := Comprehension.quotient_unique hv hx hq
  subst t
  exact add_left_cancel hq

/-- Recover the bound on the quotient required by LaverReflection.digit. -/
theorem Dig.spec : Dig B c i v ↔ lt v B ∧ ∃ q, lt q (S c) ∧ ∃ r, lt r (pow B i) ∧
    c = add r (mul (pow B i) (add v (mul B q))) := by
  constructor
  · rintro ⟨hv,q,r,hr,rfl⟩
    have hb := lt_of_le_of_lt (zero_le _) hv
    refine ⟨hv,q,lt_succ.mpr ?_,r,hr,?_⟩
    · exact le_trans (le_mul_of_pos_left hb q) (le_trans (le_add_right _ _)
        (le_trans (le_mul_of_pos_left (pow_pos hb i) _) (le_add_right _ _)))
    · rw [add_comm (mul B q) v, add_comm _ r]
  · rintro ⟨hv,q,_,r,hr,he⟩
    exact ⟨hv,q,r,hr,by rw [he, add_comm v (mul B q), add_comm r]⟩

theorem Dig.keep (hi : lt i n) (h : Dig B c i v) (x : M) :
    Dig B (add (mul (pow B n) x) c) i v := by
  obtain ⟨d,rfl⟩ := lt_iff_add.mp hi
  obtain ⟨hv,q,r,hr,rfl⟩ := h
  refine ⟨hv,add (mul (pow B d) x) q,r,hr,?_⟩
  rw [pow_add, pow_succ, mul_assoc (pow B i) (mul (pow B d) B) x,
    mul_comm (pow B d) B, mul_assoc B (pow B d) x,
    mul_add B (mul (pow B d) x) q, add_assoc _ (mul B q) v,
    mul_add (pow B i) (mul B (mul (pow B d) x)), add_assoc _ _ r]

theorem snoc (hc : lt c (pow B n)) (hv : lt v B) :
    lt (add (mul (pow B n) v) c) (pow B (S n)) ∧
    Dig B (add (mul (pow B n) v) c) n v := by
  refine ⟨lt_of_lt_of_le (add_lt_add_left hc _) ?_, hv,num 0,c,hc,?_⟩
  · rw [← mul_succ,pow_succ]
    exact mul_le_mul_left (succ_le_of_lt hv) _
  · rw [mul_zero,zero_add]

/-- Copy an entire tape after a prefix in a larger base. The last two
clauses transport every digit certificate, including all prior references. -/
theorem appendDigits {K s l : M} (hs : lt s (pow K n)) (hb : le B K)
    (full : ∀ j, lt j l → ∃ y, Dig B c j y) :
    ∃ t, lt t (pow K (add n l)) ∧
      (∀ i, lt i n → ∀ x, Dig K s i x → Dig K t i x) ∧
      (∀ j, lt j l → ∀ x, Dig B c j x → Dig K t (add n j) x) := by
  let P := fun m => le m l → ∃ t, lt t (pow K (add n m)) ∧
      (∀ i, lt i n → ∀ x, Dig K s i x → Dig K t i x) ∧
      (∀ j, lt j m → ∀ x, Dig B c j x → Dig K t (add n j) x)
  have dp : Definable P := by
    unfold P le Dig
    definable
  suffices h : P l from h (le_refl _)
  refine induction_on l dp ?_ ?_
  · intro _
    exact ⟨s,by rw [add_zero]; exact hs,fun _ _ _ h => h,
      fun j hj => False.elim (not_lt_zero j hj)⟩
  · intro m ih hml
    have hm := lt_of_lt_of_le (lt_succ_self m) hml
    obtain ⟨t,ht,left,right⟩ := ih (le_of_lt hm)
    obtain ⟨v,dv⟩ := full m hm
    obtain ⟨hnew,last⟩ := snoc ht (lt_of_lt_of_le dv.1 hb)
    refine ⟨add (mul (pow K (add n m)) v) t,by rw [add_succ]; exact hnew,?_,?_⟩
    · exact fun i hi x hx => Dig.keep (lt_of_lt_of_le hi (le_add_right n m)) (left i hi x hx) v
    · intro j hj x hx
      rcases lt_succ.mp hj with hj | eq
      · exact Dig.keep (add_lt_add_left hj n) (right j hj x hx) v
      · subst j
        rw [hx.unique dv]
        exact last

end LTF.B.Recode
