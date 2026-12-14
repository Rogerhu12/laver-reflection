import LTF.B.Recode.Digits

namespace LTF.B.Recode
open LTF.A.Model
variable {M : Type} [Ops M]

def Seen (B c i a : M) := ∃ j, lt j i ∧ Dig B c j a

def ValidRows (R : (M → Prop) → M → Prop) (B c l : M) :=
  ∀ i, lt i l → ∃ r, Dig B c i r ∧ R (Seen B c i) r

def MonotoneRows (R : (M → Prop) → M → Prop) :=
  ∀ {P Q : M → Prop} {r : M}, (∀ a, P a → Q a) → R P r → R Q r

variable [IsPA M] {B c n : M} {R : (M → Prop) → M → Prop}

/-- Move the second block by the exact length of the first block. -/
theorem attachRows {K s l : M}
    (mono : MonotoneRows R) (hs : lt s (pow K n)) (hb : le B K)
    (ok : ValidRows R K s n) (other : ValidRows R B c l) :
    ∃ t, lt t (pow K (add n l)) ∧ ValidRows R K t (add n l) ∧
      ∀ a, Seen K s n a ∨ Seen B c l a → Seen K t (add n l) a := by
  have full (j : M) (hj : lt j l) : ∃ x, Dig B c j x := by
    obtain ⟨x,d,_⟩ := other j hj
    exact ⟨x,d⟩
  obtain ⟨t,h,left,right⟩ := appendDigits hs hb full
  refine ⟨t,h,?_,?_⟩
  · intro i hi
    by_cases e : lt i n
    · obtain ⟨r,d,p⟩ := ok i e
      refine ⟨r,left i e r d,mono ?_ p⟩
      rintro a ⟨j,hj,da⟩
      exact ⟨j,hj,left j (lt_trans hj e) a da⟩
    · have shift : ∃ j, i = add n j := by
        rcases le_of_not_lt e with h' | h'
        · obtain ⟨u,hu⟩ := lt_iff_add.mp h'
          exact ⟨S u,hu⟩
        · exact ⟨num 0,h'.symm.trans (add_zero n).symm⟩
      obtain ⟨j,rfl⟩ := shift
      have hj : lt j l := by
        obtain ⟨z,hz⟩ := lt_iff_add.mp hi
        rw [add_assoc] at hz
        exact lt_iff_add.mpr ⟨z,add_left_cancel hz⟩
      obtain ⟨r,d,p⟩ := other j hj
      refine ⟨r,right j hj r d,mono ?_ p⟩
      rintro a ⟨k,hk,da⟩
      exact ⟨add n k,add_lt_add_left hk n,right k (lt_trans hk hj) a da⟩
  · rintro a (⟨j,hj,d⟩ | ⟨j,hj,d⟩)
    · exact ⟨j,lt_of_lt_of_le hj (le_add_right n l),left j hj a d⟩
    · exact ⟨add n j,add_lt_add_left hj n,right j hj a d⟩

/-- Copy two valid tapes into a common base, then write a new final row.
All uses of monotonicity keep references strictly earlier than their uses. -/
theorem joinRows {C d l z : M}
    (mono : MonotoneRows R) (a : ValidRows R B c n) (b : ValidRows R C d l)
    (step : R (fun r => Seen B c n r ∨ Seen C d l r) z) :
    ∃ K t, lt (num 1) K ∧ lt t (pow K (S (add n l))) ∧
      Dig K t (add n l) z ∧ ValidRows R K t (S (add n l)) ∧
      ∀ x, Seen B c n x ∨ Seen C d l x → Seen K t (S (add n l)) x := by
  let K := S (add (num 1) (add B (add C z)))
  have hk : lt (num 1) K := lt_succ.mpr (le_add_right _ _)
  have big : lt (add B (add C z)) K := lt_succ.mpr (le_add_left _ _)
  have big' := lt_of_le_of_lt (le_add_left B _) big
  have kb := le_of_lt (lt_of_le_of_lt (le_add_right B _) big)
  have kc := le_of_lt (lt_of_le_of_lt (le_add_right C _) big')
  have kz := lt_of_le_of_lt (le_add_left C z) big'
  have empty : ValidRows R K (num 0) (num 0) :=
    fun i hi => False.elim (not_lt_zero i hi)
  have bound : lt (num 0) (pow K (num 0)) := by rw [pow_zero]; exact zero_lt_one
  obtain ⟨s,hs,firstRows,sa⟩ := attachRows (R := R) mono bound kb empty a
  rw [zero_add] at hs firstRows sa
  obtain ⟨t,ht,ab,sb⟩ := attachRows (R := R) mono hs kc firstRows b
  obtain ⟨hu,last⟩ := snoc ht kz
  have transfer (x : M) (hx : Seen B c n x ∨ Seen C d l x) :
      Seen K (add (mul (pow K (add n l)) z) t) (add n l) x := by
    have h := sb x (Or.elim hx (fun h => .inl (sa x (.inr h))) (fun h => .inr h))
    obtain ⟨j,hj,dj⟩ := h
    exact ⟨j,hj,Dig.keep hj dj z⟩
  refine ⟨K,add (mul (pow K (add n l)) z) t,hk,hu,last,?_,?_⟩
  · intro i hi
    rcases lt_succ.mp hi with he | he
    · obtain ⟨r,dr,pr⟩ := ab i he
      refine ⟨r,Dig.keep he dr z,mono ?_ pr⟩
      rintro x ⟨j,hj,dj⟩
      exact ⟨j,hj,Dig.keep (lt_trans hj he) dj z⟩
    · subst i
      exact ⟨z,last,mono transfer step⟩
  · intro x hx
    obtain ⟨j,hj,dj⟩ := transfer x hx
    exact ⟨j,lt_trans hj (lt_succ_self _),dj⟩

end LTF.B.Recode
