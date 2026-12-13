import LTF.H.Digit

/-! Appending one row in an arbitrary model of PA. The base, the length of
the existing tape and all quotient witnesses are internal numbers. -/
namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M] [IsPA M] {B c n x i v : M}

def pushDigit (B c n x : M) := add c (mul (pow B n) x)

theorem push_lt (hc : lt c (pow B n)) (hx : lt x B) :
    lt (pushDigit B c n x) (pow B (S n)) := by
  rw [pushDigit, add_comm, pow_succ]
  apply lt_of_lt_of_le (add_lt_add_left hc _)
  rw [← mul_succ]
  exact mul_le_mul_left (succ_le_of_lt hx) _

theorem push_last (hc : lt c (pow B n)) (hx : lt x B) :
    Digit B (pushDigit B c n x) n x := by
  refine ⟨hx, num 0, zero_lt_succ _, c, hc, ?_⟩
  rw [mul_zero, add_zero, pushDigit]

/-- The digit and low remainder at i are unchanged. The contribution of
the new digit is absorbed entirely into the quotient above i. -/
theorem push_keep (hi : lt i n) (d : Digit B c i v) (hb : lt (num 1) B) :
    Digit B (pushDigit B c n x) i v := by
  obtain ⟨k,rfl⟩ := lt_iff_add.mp hi
  obtain ⟨hv,q,_,r,hr,hc⟩ := d
  let t := add q (mul (pow B k) x)
  have eq : pushDigit B c (add i (S k)) x =
      add r (mul (pow B i) (add v (mul B t))) := by
    unfold t pushDigit
    rw [hc, pow_add, pow_succ, mul_comm (pow B k) B, mul_assoc (pow B i),
      mul_assoc B, add_assoc r, ← mul_add (pow B i), add_assoc v, ← mul_add B]
  refine ⟨hv,t,?_,r,hr,eq⟩
  rw [eq]
  have pos := lt_trans zero_lt_one hb
  apply lt_succ.mpr
  exact le_trans (le_mul_of_pos_left pos t) (le_trans (le_add_left _ _)
    (le_trans (le_mul_of_pos_left (pow_pos pos i) _) (le_add_left _ _)))

end LTF.H
