import LTF.GROWTH.Small.Descend

/-! A block of repeated digits is advanced in one step.  The only
exception to the strict estimate, t = B = 0, is the identity row. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

abbrev top (n : M) := S (mul n n)

def Block (n t b : M) := le (add t n) (mul n n) ∧
    PowDiv (add t n) b ∧ lt b (P (mul n n))

theorem Block.endLe (h : Block n t b) : le (add b (P (add t n))) (P (mul n n)) :=
  alignedGap h.2.1 (powDiv_pow.mpr h.1) h.2.2

theorem Block.small (h : Block n t b) (low : lt x (P n)) :
    lt (add b (mul (P t) x)) (P (mul n n)) := by
  have q := h.endLe
  rw [show P (add t n) = mul (P t) (P n) from pow_add ..] at q
  exact lt_of_lt_of_le (add_lt_add_left (mul_lt_mul_of_pos_left low (two_pow_pos t)) b) q

theorem Block.inside (h : Block n t b) (pos : lt (num 0) x) (low : lt (S x) (P n))
    (f : S a = add (add b (mul (P t) x)) (P t)) :
    Window n t a ∧ lt (S a) (P (mul n n)) := by
  have z : S a = add b (mul (P t) (S x)) := by rw [mul_succ,← add_assoc,f]
  refine ⟨⟨?_,?_⟩,by rw [z]; exact h.small low⟩
  · obtain ⟨u,e⟩ := h.2.1.down (le_add_right ..)
    refine ⟨add u (S x),?_⟩
    rw [z,e,mul_add]
  have r : lt (mul (P t) (S x)) (P (add t n)) := by
    rw [show P (add t n) = mul (P t) (P n) from pow_add ..]
    exact mul_lt_mul_of_pos_left low (two_pow_pos _)
  rw [z,cutLeft _ _ h.2.1,smallCut r,mul_succ]
  exact lt_add_of_pos_left (mul_pos (two_pow_pos _) pos) _

theorem Block.force (h : Block n t b) (ex : t ≠ num 0 ∨ b ≠ num 0)
    (e : S a = add (add b (mul (P t) x)) (P t)) (lo : lt (S a) (P (mul n n))) :
    t ≠ num 0 ∨ le (P n) (cut (mul n n) a) := by
  by_cases z : t = num 0
  · subst t
    have positive := (zero_le b).resolve_right (Ne.symm (ex.resolve_left (fun r => r rfl)))
    have q := alignedGap (powDiv_zero _) h.2.1 positive
    rw [zero_add,zero_add] at q
    rw [show P (num 0 : M) = num 1 from pow_zero _,one_mul] at e
    have f : a = add b x := succ_inj (show S a = S (add b x) from e)
    rw [smallCut (lt_trans (lt_succ_self _) lo),f]
    exact .inr (le_trans q (le_add_right ..))
  exact .inl z

theorem stride (q : lt (num 1) (P i)) (cover : Covers C (P i))
    (room : lt (mul (P i) (P i)) s) (d : PowDiv i t)
    (h : Block (P i) t b) (ex : t ≠ num 0 ∨ b ≠ num 0)
    (pos : lt (num 0) x) (low : lt (S x) (P (P i))) :
    ev C (top (P i)) (add b (mul (P t) x)) (add b (P t)) =
      add b (mul (P t) (S x)) := by
  let n := P i
  let k := add b (mul (P t) x)
  have base : PowDiv t k := by
    obtain ⟨u,e⟩ := h.2.1.down (le_add_right ..)
    exact ⟨add u x,by unfold k; rw [e,mul_add]⟩
  obtain ⟨a,e⟩ := pos_is_succ (lt_of_le_of_lt (zero_le k) (lt_add_of_pos_right k (two_pow_pos t)))
  have relation : S a = add k (P t) := e.symm
  obtain ⟨window,stop⟩ := h.inside pos low relation
  have live := (leap C q cover room d h.1 window).2 (h.force ex relation stop)
  have bound := succ_le_of_lt live
  obtain ⟨high,eq⟩ := addAny C d (lt_of_le_of_lt h.1 room) base relation
  have ls := succ_le_of_lt room
  have kill : ev C (top n) k b = num 0 := by
    apply (evDiv C ls b).mpr
    exact le_trans bound (le_trans high (C.table.act_mono
      ((val2_spec (le_trans h.1 (le_of_lt room)) b).mpr h.2.1)))
  have y := congrArg (cut (top n)) eq
  rw [evDown C bound,cutCut bound,← relation,smallCut
    (lt_trans stop (pow_lt_pow_two (lt_succ_self _)))] at y
  rw [evRestart C ls kill (P t),y,relation,mul_succ,← add_assoc]

#print axioms stride
end LTF.GROWTH.Small
