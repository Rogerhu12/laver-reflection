import LTF.I.Digits

/-! Induct along a row starting at column one, then wrap to zero.
A second induction, on distance from the top, excludes all nonzero
idempotents. Both inductions use formulas of the shared PA. -/
namespace LTF.I.Tables
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {d c a : M}

set_option maxHeartbeats 1000000

theorem around (hd : lt (num 1) d) (g : Good d c) (ha : lt a d)
    (P : M → M → Prop) (hp : Definable₂ P)
    (start : ∀ x, lt x d → Cell d c a (num 1) x → P (num 1) x)
    (advance : ∀ b, lt b d → ∀ t, lt t d → Cell d c b (num 1) t →
      ∀ x, lt x d → Cell d c a b x → P b x →
      ∀ z, lt z d → Cell d c a t z → P t z) :
    ∀ b, lt b d → ∀ x, lt x d → Cell d c a b x → P b x := by
  have positive (b : M) : lt (num 0) b → lt b d →
      ∀ x, lt x d → Cell d c a b x → P b x := by
    apply induction_on (P := fun b => lt (num 0) b → lt b d →
      ∀ x, lt x d → Cell d c a b x → P b x) b (by unfold Cell S; definable)
    · intro h
      exact (lt_irrefl _ h).elim
    intro u ih _ hu
    have ub := lt_trans (lt_succ_self _) hu
    rcases zero_le u with pos|e
    · obtain ⟨x,hx,cx⟩ := g.1 a ha u ub
      exact advance u ub _ hu ((g.2.1 u ub).1 hu) x hx cx (ih pos ub x hx cx)
    · rw [← e, ← numeral]
      exact start
  intro b hb
  rcases zero_le b with pos|e
  · exact positive b pos hb
  rw [← e]
  obtain ⟨u,hu⟩ := pos_is_succ (lt_trans zero_lt_one hd)
  have ub : lt u d := by rw [hu]; exact lt_succ_self _
  have up : lt (num 0) u := by
    rcases zero_le u with h|h
    · exact h
    · rw [← h, ← numeral] at hu
      rw [hu] at hd
      exact (lt_irrefl _ hd).elim
  obtain ⟨x,hx,cx⟩ := g.1 a ha u ub
  exact advance u ub _ (lt_trans zero_lt_one hd) ((g.2.1 u ub).2 hu.symm)
    x hx cx (positive u up ub x hx cx)

theorem identity_row (hd : lt (num 1) d) (g : Good d c) (b : M) (hb : lt b d) :
    Cell d c (num 0) b b := by
  have h0 := lt_trans zero_lt_one hd
  have first : Cell d c (num 0) (num 1) (num 1) := by
    have h := g.2.1 (num 0) h0
    rw [← numeral] at h
    exact h.1 hd
  obtain ⟨x,hx,cx⟩ := g.1 _ h0 b hb
  have eq : x = b := by
    refine around hd g h0 (fun i j => j = i) (by definable)
      (fun _ _ h => unique h first) ?_ b hb x hx cx
    intro i hi t _ ht y _ cy ey z _ cz
    subst y
    exact unique cz (next hd g h0 hi ht cy first ht)
  exact eq ▸ cx

def Higher (d c a : M) : Prop :=
  ∀ b, lt b d → ∀ x, lt x d → Cell d c a b x → x = num 0 ∨ lt a x

theorem higher_step (hd : lt (num 1) d) (g : Good d c) (ha : lt a d)
    (ih : ∀ x, lt a x → lt x d → Higher d c x) : Higher d c a := by
  have first (y : M) (_ : lt y d) (hy : Cell d c a (num 1) y) :
      y = num 0 ∨ lt a y := by
    rcases succ_le_of_lt ha with hl|he
    · rw [unique hy ((g.2.1 a ha).1 hl)]
      exact .inr (lt_succ_self _)
    · exact .inl (unique hy ((g.2.1 a ha).2 he))
  refine around hd g ha (fun _ x => x = num 0 ∨ lt a x) (by definable) first ?_
  intro b hb t _ ht x hx cx px z _ cz
  obtain ⟨y,hy,cy⟩ := g.1 a ha _ hd
  obtain ⟨w,hw,cw⟩ := g.1 x hx y hy
  rw [unique cz (next hd g ha hb ht cx cy cw)]
  rcases px with rfl|ax
  · rw [unique cw (identity_row hd g y hy)]
    exact first y hy cy
  · exact (ih x ax hx y hy w hw cw).imp_right (lt_trans ax)

theorem higher (hd : lt (num 1) d) (g : Good d c) (ha : lt a d) : Higher d c a := by
  have bound (n : M) : ∀ u, lt u d → le d (add u n) → Higher d c u := by
    apply induction_on (P := fun n => ∀ u, lt u d → le d (add u n) → Higher d c u)
      n (by unfold Higher le Cell S; definable)
    · intro u hu h
      rw [add_zero] at h
      exact (not_lt_of_le h hu).elim
    intro t ih u hu h
    apply higher_step hd g hu
    intro v hv vd
    rw [add_succ, ← succ_add] at h
    exact ih v vd (le_trans h (add_le_add_right (succ_le_of_lt hv) t))
  exact bound d a ha (le_add_left _ _)

/-- Left distributivity carries the idempotent zero to an idempotent. -/
theorem origin (hd : lt (num 1) d) (g : Good d c) (ha : lt a d) :
    Cell d c a (num 0) (num 0) := by
  have h0 := lt_trans zero_lt_one hd
  obtain ⟨x,hx,y,hy,z,hz,w,hw,xx,yy,zz,ww,eq⟩ := g.2.2 a ha _ h0 _ h0
  have e := unique xx (identity_row hd g _ h0)
  subst x
  have e := unique zz yy
  subst z
  have e := unique ww yy
  subst w
  rcases higher hd g hy y hy y hy eq with h|h
  · exact h ▸ yy
  · exact (lt_irrefl _ h).elim

end LTF.I.Tables
