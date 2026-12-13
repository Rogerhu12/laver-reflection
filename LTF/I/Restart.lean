import LTF.I.Digits

/-! A repeated entry at column zero gives a cyclic shift of the entire
row. The induction predicate only quantifies over numbers of the model. -/
namespace LTF.I.Tables
open LTF.A.Model

variable {M : Type} [Ops M] [IsPA M] {d c a b j t x : M}

/-- Take one cyclic step backwards on the target column. If the
target is zero then b+j is already the last column. -/
private theorem previous (g : Good d c) (ht : lt t d)
    (h : add (S b) j = t ∨ add (S b) j = add d t) :
    ∃ u, lt u d ∧ (add b j = u ∨ add b j = add d u) ∧ Cell d c u (num 1) t := by
  rw [succ_add] at h
  rcases zero_or_succ t with rfl | ⟨u,rfl⟩
  · have endCol := h.resolve_left (succ_ne_zero _)
    rw [add_zero] at endCol
    have hu : lt (add b j) d := by rw [← endCol]; exact lt_succ_self _
    exact ⟨_, hu, .inl rfl, (g.2.1 _ hu).2 endCol⟩
  · have hu := lt_trans (lt_succ_self _) ht
    rw [add_succ] at h
    exact ⟨u, hu, h.imp succ_inj succ_inj, (g.2.1 _ hu).1 ht⟩

/-- The same intermediate digit is sent to the same output even
when the second successor wraps around. -/
private theorem advance (hd : lt (num 1) d) (g : Good d c) (ha : lt a d)
    (hb : lt (S b) d) {u : M} (hu : lt u d) (step : Cell d c u (num 1) t)
    (agree : ∀ v, Cell d c a b v → Cell d c a u v)
    (hx : Cell d c a (S b) x) : Cell d c a t x := by
  have h := lt_trans (lt_succ_self _) hb
  obtain ⟨v,hv,av⟩ := g.1 a ha b h
  obtain ⟨y,hy,ay⟩ := g.1 a ha (num 1) hd
  obtain ⟨z,_,vz⟩ := g.1 v hv y hy
  have lhs := Tables.next hd g ha h ((g.2.1 _ h).1 hb) av ay vz
  rw [unique hx lhs]
  exact Tables.next hd g ha hu step (agree v av) ay vz

/-- This holds for every row. The bounds constrain the two column
indices, and the induction also covers nonstandard column indices. -/
theorem cyclic_restart (hd : lt (num 1) d) (g : Good d c) (ha : lt a d)
    (hj : lt j d) {v : M} (origin : Cell d c a (num 0) v) (atShift : Cell d c a j v) :
    lt b d → ∀ t, lt t d → (add b j = t ∨ add b j = add d t) →
      ∀ x, Cell d c a b x → Cell d c a t x := by
  let P (i : M) := lt i d → ∀ t, lt t d → (add i j = t ∨ add i j = add d t) →
    ∀ x, Cell d c a i x → Cell d c a t x
  have defin : Definable P := by
    unfold Definable P Cell S
    definable
  apply induction_on b defin
  · intro _ t _ eq x hx
    rw [zero_add] at eq
    have e : j = t := eq.resolve_right fun he => not_lt_of_le (le_add_right d t) (he ▸ hj)
    rw [← e, unique hx origin]
    exact atShift
  · intro i ih hi t ht eq x hx
    obtain ⟨u,hu,offset,step⟩ := previous g ht eq
    exact advance hd g ha hi hu step (ih (lt_trans (lt_succ_self _) hi) u hu offset) hx

theorem diff_of_origin (hd : lt (num 1) d) (g : Good d c) (hj : lt j d)
    (origin : Cell d c (num 1) (num 0) (num 0)) :
    Diff d c j ↔ ¬ Cell d c (num 1) j (num 0) := by
  constructor
  · rintro ⟨b,hb,t,ht,x,_,y,_,eq,hx,hy,ne⟩ atShift
    have offset := Classical.or_iff_not_imp_left.mpr eq
    exact ne (unique (cyclic_restart hd g hd hj origin atShift hb t ht offset x hx) hy)
  · intro notZero
    have h0 := lt_trans zero_lt_one hd
    obtain ⟨y,hy,h⟩ := g.1 (num 1) hd j hj
    refine ⟨num 0,h0,j,hj,num 0,h0,y,hy,fun h' => False.elim (h' (zero_add j)),origin,h,?_⟩
    rintro rfl
    exact notZero h

end LTF.I.Tables
