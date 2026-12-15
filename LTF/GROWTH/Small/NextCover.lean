import LTF.GROWTH.Small.Cover

/-! The only new interval below N² starts at 1. The old intervals
are multiplied by the scale itself. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem predTwo (u : lt (num 1) n) : ∃ a, S (S a) = P n := by
  have l := lt_trans u (lt_two_pow_self n)
  obtain ⟨b,v⟩ := pos_is_succ (lt_trans zero_lt_one l)
  rw [v,numeral 0] at l
  have p : lt (num 0) b := by
    rcases lt_succ.mp l with r|r
    · exact lt_trans (zero_lt_succ _) r
    rw [← r]
    exact zero_lt_succ _
  obtain ⟨a,w⟩ := pos_is_succ p
  exact ⟨a,(congrArg S w).symm.trans v.symm⟩

theorem coversSquare (small : Covers C (P i)) (scale : Scaling C (P i))
    (q : lt (num 1) (P i)) (top : lt (mul (P i) (P i)) s) :
    Covers C (mul (P i) (P i)) := by
  let n := P i
  have p := two_pow_pos i
  obtain ⟨a,e⟩ := predTwo q
  have row := scale a e
  intro x h r
  by_cases t : lt x n
  · exact ⟨_,_,zero_lt_one,by rw [numeral 0]; exact succ_le_of_lt h,t,
      le_mul_of_pos_right _ p,lowTriple C q top e row⟩
  obtain ⟨j,b,l,v⟩ := divide x n p
  have pos : lt (num 0) j := by
    rcases zero_le j with z|z
    · exact z
    rw [← z,mul_zero,add_zero] at v
    exact (t (by rw [v]; exact l)).elim
  have above : le (mul n j) x := by rw [v]; exact le_add_left ..
  have low : lt x (mul n (S j)) := by
    rw [v,mul_succ,add_comm b]
    exact add_lt_add_left l _
  have jn : lt j n := by
    apply Classical.byContradiction
    intro bad
    exact not_lt_of_le (le_trans (mul_le_mul_left (le_of_not_lt bad) n) above)
      (lt_trans (lt_succ_self _) r)
  rcases succ_le_of_lt jn with u|u
  · exact liftCover C row small p pos u above low
  have eq : mul n n = add (mul n j) n := by
    exact (congrArg (mul n) u.symm).trans (mul_succ ..)
  exact rightCover C (i := i) ⟨j,rfl⟩ (mul_pos p pos) eq top above r

theorem coverTwo : Covers C (num 2) := by
  intro x u b
  rw [numeral 1] at b
  have q := succ_le_of_lt u
  rw [← numeral 0] at q
  exact (not_lt_of_le (succMono q) b).elim

#print axioms coversSquare
end LTF.GROWTH.Small
