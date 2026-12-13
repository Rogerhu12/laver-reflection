import LTF.A.TapeSpec
import LTF.A.TapeDigits

/-!
# Joining coded proofs in a model of PA

A change of base and a block concatenation preserve each dependency at an
earlier index. Only the arithmetic of digits needs induction in the model.
The rule itself may be any monotone relation.
-/

namespace LTF.A.Model.Sequence

variable {M : Type} [Ops M] [IsPA M]
variable {R : (M → Prop) → M → Prop} {B C c d l m i x y z : M}

private theorem Good.copyStep (h : Good R B l c) (mono : Monotone R)
    (f : M → M) (hf : ∀ {u v}, lt u v → lt (f u) (f v))
    (copy : ∀ j, lt j l → ∀ r, Read B c j r → Read C d (f j) r)
    (hi : lt i l) : ∃ r, Read C d (f i) r ∧ R (Seen C d (f i)) r := by
  obtain ⟨r,hr,step⟩ := h.2.2 i hi
  refine ⟨r,copy i hi r hr,mono ?_ r step⟩
  rintro v ⟨j,hj,hv⟩
  exact ⟨f j,hf hj,copy j (lt_trans hj hi) v hv⟩

/-- Transfer the entire proof to a larger base, retaining every cited line. -/
theorem Good.rebase (h : Good R B l c) (mono : Monotone R) (hbc : le B C) :
    ∃ d, Good R C l d ∧ ∀ r, Seen B c l r → Seen C d l r := by
  have full : ∀ i, lt i l → ∃ r, Read B c i r := by
    intro j hj
    obtain ⟨r,hr,_⟩ := h.2.2 j hj
    exact ⟨r,hr⟩
  obtain ⟨t,ht,copy⟩ := widen h.1 hbc full
  refine ⟨t,⟨lt_of_lt_of_le h.1 hbc,ht,?_⟩,?_⟩
  · intro j hj
    exact h.copyStep mono id (fun k => k) copy hj
  · rintro r ⟨j,hj,hr⟩
    exact ⟨j,hj,copy j hj r hr⟩

private theorem split_index (hi : lt i (add l m)) :
    lt i l ∨ ∃ j, lt j m ∧ i = add l j := by
  rcases lt_trichotomy i l with k | k | k
  · exact .inl k
  · subst i
    refine .inr ⟨num 0,?_,(add_zero _).symm⟩
    rcases zero_le m with h | h
    · exact h
    · rw [← h,add_zero] at hi
      exact False.elim (lt_irrefl _ hi)
  · obtain ⟨j,rfl⟩ := lt_iff_add.mp k
    exact .inr ⟨S j,Classical.byContradiction fun hn =>
      not_lt_of_le (add_le_add_left (le_of_not_lt hn) l) hi,rfl⟩

/-- The joined proof retains all lines of both input proofs as available premises. -/
theorem Good.join (h : Good R B l c) (g : Good R B m d) (mono : Monotone R) :
    ∃ t, Good R B (add l m) t ∧
      (∀ r, Seen B c l r → Seen B t (add l m) r) ∧
      (∀ r, Seen B d m r → Seen B t (add l m) r) := by
  obtain ⟨t,ht,left,right⟩ := append h.1 h.2.1 g.2.1
  refine ⟨t,⟨h.1,ht,?_⟩,?_,?_⟩
  · intro j hj
    rcases split_index hj with k | ⟨i,hi,rfl⟩
    · exact h.copyStep mono id (fun p => p) left k
    · exact g.copyStep mono (add l) (fun p => add_lt_add_left p l)
        (fun a _ => right a) hi
  · rintro r ⟨j,hj,hr⟩
    exact ⟨j,lt_of_lt_of_le hj (le_add_right _ _),left j hj r hr⟩
  · rintro r ⟨j,hj,hr⟩
    exact ⟨add l j,add_lt_add_left hj l,right j r hr⟩

/-- Append one justified line and return a proof whose last entry is that line. -/
theorem Good.finish (h : Good R B l c) (mono : Monotone R) (hz : lt z B)
    (rule : R (Seen B c l) z) : Prov R z := by
  obtain ⟨hz',rz⟩ := single hz
  obtain ⟨t,ht,left,right⟩ := append h.1 h.2.1 hz'
  have last : Read B t l z := by simpa only [add_zero] using right _ _ rz
  refine ⟨B,S l,t,⟨h.1,ht,?_⟩,l,lt_succ_self _,rfl,last⟩
  intro j hj
  rcases lt_succ.mp hj with k | rfl
  · exact h.copyStep mono id (fun p => p) left k
  · refine ⟨z,last,mono ?_ z rule⟩
    rintro r ⟨j,hj,hr⟩
    exact ⟨j,hj,left j hj r hr⟩

theorem emit (mono : Monotone R) (rule : R (fun _ => False) z) : Prov R z := by
  let B := S (add (num 1) z)
  have h : Good R B (num 0) (num 0) := by
    refine ⟨lt_succ.mpr (le_add_right _ _),?_,fun j hj => False.elim (not_lt_zero j hj)⟩
    rw [pow_zero]
    exact zero_lt_one
  exact h.finish mono (lt_succ.mpr (le_add_left _ _)) (mono (fun _ e => e.elim) z rule)

theorem emitOne (mono : Monotone R) (hx : Prov R x) (rule : R (fun r => r = x) z) :
    Prov R z := by
  obtain ⟨B,l,c,h,i,hi,_,rx⟩ := hx
  let C := S (add B z)
  have hbc : le B C := le_of_lt (lt_succ.mpr (le_add_right _ _))
  obtain ⟨d,g,f⟩ := h.rebase mono hbc
  refine g.finish mono (lt_succ.mpr (le_add_left _ _)) (mono ?_ z rule)
  rintro r rfl
  exact f r ⟨i,hi,rx⟩

theorem emitTwo (mono : Monotone R) (hx : Prov R x) (hy : Prov R y)
    (rule : R (fun r => r = x ∨ r = y) z) : Prov R z := by
  obtain ⟨B,l,c,h,i,hi,_,rx⟩ := hx
  obtain ⟨C,m,d,g,j,hj,_,ry⟩ := hy
  let D := S (add (add B C) z)
  have hD : le (add B C) D := le_of_lt (lt_succ.mpr (le_add_right _ _))
  obtain ⟨u,a,f⟩ := h.rebase mono (le_trans (le_add_right _ _) hD)
  obtain ⟨v,b,q⟩ := g.rebase mono (le_trans (le_add_left _ _) hD)
  obtain ⟨t,p,left,right⟩ := a.join b mono
  refine p.finish mono (lt_succ.mpr (le_add_left _ _)) (mono ?_ z rule)
  rintro r (rfl | rfl)
  · exact left _ (f _ ⟨i,hi,rx⟩)
  · exact right _ (q _ ⟨j,hj,ry⟩)

end LTF.A.Model.Sequence
