import LTF.I.Table

/-! A digit at a fixed address is unique in every PA model.
Only the two displayed quotient decompositions are used. -/
namespace LTF.I.Tables
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {d c a b x y : M}

private theorem divide {p r u s v : M} (hr : lt r p) (hs : lt s p)
    (h : add r (mul p u) = add s (mul p v)) : u = v := by
  have bound {i j x y : M} (hx : lt x p) (e : add x (mul p i) = add y (mul p j)) :
      le j i := by
    apply le_of_not_lt
    intro hij
    have h₁ := add_lt_add_right hx (mul p i)
    rw [e, add_comm p, ← mul_succ] at h₁
    exact not_lt_of_le
      (le_trans (mul_le_mul_left (succ_le_of_lt hij) p) (le_add_left _ _)) h₁
  exact le_antisymm (bound hs h.symm) (bound hr h)

theorem unique (h : Cell d c a b x) (k : Cell d c a b y) : x = y := by
  obtain ⟨hx,q,_,r,hr,hc⟩ := h
  obtain ⟨hy,t,_,s,hs,kc⟩ := k
  have e := divide hr hs (hc.symm.trans kc)
  have f := divide hx hy e
  rw [f] at e
  exact add_right_cancel e

/-- Apply left distributivity with third argument one, then identify
all four intermediate readings at their specified addresses. -/
theorem next (hd : lt (num 1) d) (g : Good d c) (ha : lt a d) (hb : lt b d)
    {t z : M} (ht : Cell d c b (num 1) t) (hx : Cell d c a b x)
    (hy : Cell d c a (num 1) y) (hz : Cell d c x y z) : Cell d c a t z := by
  obtain ⟨u,_,v,_,w,_,r,_,hu,hv,hw,hr,hvw⟩ := g.2.2 a ha b hb (num 1) hd
  rw [unique hu ht] at hr
  rw [unique hv hx, unique hw hy] at hvw
  rw [unique hvw hz] at hr
  exact hr

end LTF.I.Tables
