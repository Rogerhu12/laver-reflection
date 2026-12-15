import LTF.GROWTH.Small.BlockRow

/-! Work with endpoints rather than an explicit expansion into binary
digits. At a block boundary the first half determines the starting
value of the second half, and the latter recovers the final endpoint. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

def Burst (n z j : M) :=
  ∀ b x y, PowDiv (mul n j) b → lt b (P (mul n n)) →
    ev C (top n) z x = b → S y = add x (P j) →
    S (ev C (top n) z y) = add b (P (mul n j))

theorem burstZero (n z : M) : Burst C n z (num 0) := by
  intro b x y _ _ f e
  rw [show P (num 0 : M) = num 1 from pow_zero _] at e
  have t : y = x := succ_inj e
  rw [t,f,mul_zero,show P (num 0 : M) = num 1 from pow_zero _,S]

theorem burstMid (q : lt (num 1) (P i)) (cover : Covers C (P i))
    (room : lt (mul (P i) (P i)) s) (e : S (S z) = P (P i))
    (h : Block (P i) (mul (P i) j) b) (first : Burst C (P i) z j)
    (f : ev C (top (P i)) z x = b) :
    ev C (top (P i)) z (add x (P j)) = add b (mul (P (mul (P i) j)) (S z)) := by
  obtain ⟨y,u⟩ := pos_is_succ (lt_of_le_of_lt (zero_le x) (lt_add_of_pos_right x (two_pow_pos j)))
  have a := first b x y (h.2.1.down (le_add_right ..)) h.2.2 f u.symm
  rw [u,evStep C (succ_le_of_lt room)]
  exact blockRow C q cover room ⟨j,rfl⟩ h a (zero_lt_succ _)
    (by rw [← e]; exact lt_succ_self _)

theorem burstStep (q : lt (num 1) (P i)) (cover : Covers C (P i))
    (room : lt (mul (P i) (P i)) s) (e : S (S z) = P (P i))
    (l : lt j (P i)) (first : Burst C (P i) z j) :
    Burst C (P i) z (S j) := by
  intro b x y base low f u
  let n := P i
  let t := mul n j
  have h : Block n t b :=
    ⟨by unfold t; rw [← mul_succ]; exact mul_le_mul_left (succ_le_of_lt l) _,
      by unfold t; rw [← mul_succ]; exact base,low⟩
  have mid := burstMid C q cover room e h first f
  have d : PowDiv t (add b (mul (P t) (S z))) := by
    obtain ⟨a,v⟩ := h.2.1.down (le_add_right ..)
    exact ⟨add a (S z),by rw [v,mul_add]⟩
  have v : lt (S z) (P n) := by rw [← e]; exact lt_succ_self _
  have u' : S y = add (add x (P j)) (P j) := by rw [u,add_assoc,powerStep]
  have g := first _ _ y d (h.small v) mid u'
  refine g.trans ?_
  change add (add b (mul (P t) (S z))) (P t) = add b (P (mul n (S j)))
  rw [add_assoc,← mul_succ,e,mul_succ,show P (add t n) = mul (P t) (P n) from pow_add ..]

theorem burst (q : lt (num 1) (P i)) (cover : Covers C (P i))
    (room : lt (mul (P i) (P i)) s) (e : S (S z) = P (P i))
    (l : le j (P i)) : Burst C (P i) z j := by
  have df : Definable (Burst C (P i) z) := by unfold Burst top; small_def
  exact reach df (burstZero C (P i) z) (fun _ a => burstStep C q cover room e a) l

#print axioms burst
end LTF.GROWTH.Small
