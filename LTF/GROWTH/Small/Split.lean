import LTF.GROWTH.Small.Triple

/-! Dyadic intervals ending at the same boundary give the rows used
in the descent on the projected row number. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem plusDiv (e : M) (h : PowDiv e u) : PowDiv e (add u (P e)) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨S q,(mul_succ ..).symm⟩

theorem stripDiv (h : PowDiv i t) (b : lt (num 0) t) :
    ∃ u, PowDiv i u ∧ t = add u (P i) := by
  obtain ⟨q,rfl⟩ := h
  rcases zero_or_succ q with rfl|⟨v,rfl⟩
  · rw [mul_zero] at b
    exact (lt_irrefl _ b).elim
  exact ⟨_,⟨v,rfl⟩,mul_succ ..⟩

theorem lowerShift (ih : ∀ j, lt j t → Shift C j)
    (r : lt u t) (h : PowDiv i u) (b : lt (num 0) u)
    (l : lt (add u (P i)) s) : Stretch C u (P i) := by
  obtain ⟨v,d,q⟩ := stripDiv h b
  exact (ih _ r _ v d q l).2

theorem dyad (ih : ∀ j, lt j t → Shift C j) (d : PowDiv (S i) u)
    (e : t = add u (P (S i))) (l : lt t s) :
    Three C u (add u (P i)) t := by
  have f : add (P i) (P i) = P (S i) := (two_pow_succ _).symm
  have lo : le (P (S i)) t := by rw [e]; exact le_add_left ..
  have li := lt_of_lt_of_le (pow_lt_pow_two (lt_succ_self i)) lo
  have q := lowerShift C ih li (powDiv_pow.mpr (le_refl _)) (two_pow_pos i)
    (by rw [f]; exact lt_of_le_of_lt lo l)
  have m := threeOfStretch q (two_pow_pos i)
  rw [f] at m
  rcases zero_le u with pos|z
  · have r : lt u t := by rw [e]; exact lt_add_of_pos_right _ (two_pow_pos _)
    have y := lowerShift C ih r d pos (by rw [← e]; exact l)
    obtain ⟨a,w⟩ := pos_is_succ (two_pow_pos u)
    have g := m.move a
    rw [y _ w.symm _ (zero_le _),add_zero,y _ w.symm _ (le_of_lt (pow_lt_pow_two
      (lt_succ_self i))),y _ w.symm _ (le_refl _),← e] at g
    exact g
  rw [e,← z,zero_add,zero_add]
  exact m

theorem dyadCross (ih : ∀ j, lt j t → Shift C j) (l : lt t s)
    (h : ¬ PowDiv t a) (d : PowDiv i u) (e : t = add u (P i)) (b : lt (J C a u) t) :
    ∃ x y, Three C x y t ∧ lt (J C a x) t ∧ le t (J C a y) := by
  let R := fun k => ∀ v, PowDiv k v → t = add v (P k) → lt (J C a v) t →
    ∃ x y, Three C x y t ∧ lt (J C a x) t ∧ le t (J C a y)
  have dr : Definable R := by unfold R Three; small_def
  refine induction_on i dr ?_ ?_ u d e b
  · intro v _ p q
    rw [show P (num 0 : M) = num 1 from pow_zero _] at p
    have p' : t = S v := p
    rw [p'] at h l q
    exact (not_lt_of_le (evSharp C (lt_trans (lt_succ_self _) l) h) q).elim
  intro j before v p q low
  by_cases r : lt (J C a (add v (P j))) t
  · exact before _ (plusDiv j (p.down (le_of_lt (lt_succ_self _))))
      (by rw [q,add_assoc,two_pow_succ]) r
  exact ⟨_,_,dyad C ih p q l,low,le_of_not_lt r⟩

#print axioms dyadCross
end LTF.GROWTH.Small
