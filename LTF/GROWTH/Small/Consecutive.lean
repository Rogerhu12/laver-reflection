import LTF.GROWTH.Small.Second

/-! Consecutive images of row one are the last two points of
a transported three-point row. For other rows the same transport
preserves any lower bound on the initial gap. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem moveIndex (l : lt (S i) s) :
    ∃ b, J C b (num 0) = i ∧ J C b (num 1) = S i ∧
      (lt (num 0) i → val2 s b = num 0) := by
  rcases zero_le i with pos|z
  · have r : lt (add i (P (num 0))) s := by
      rw [show P (num 0 : M) = num 1 from pow_zero _]
      exact l
    have f := (shifted C pos (powDiv_base _) r).2
    obtain ⟨b,q⟩ := pos_is_succ (two_pow_pos i)
    have p : J C b (num 0) = i := (f b q.symm _ (zero_le _)).trans (add_zero _)
    have u : J C b (num 1) = S i :=
      f b q.symm _ (by rw [show P (num 0 : M) = num 1 from pow_zero _]; exact le_refl _)
    have d : PowDiv i (S b) := by rw [← q]; exact powDiv_pow.mpr (le_refl i)
    refine ⟨b,p,u,fun _ => le_antisymm (le_of_not_lt ?_) (zero_le _)⟩
    intro h
    exact innerOdd zero_lt_one (d.down (by rw [numeral 0]; exact succ_le_of_lt pos))
      (by rw [numeral 0]; exact succ_le_of_lt h) ((val2_spec (val2_bound ..) b).mp (le_refl _))
  rw [← z] at l ⊢
  exact ⟨num 0,C.table.atZero (zero_le _),C.table.atZero (by rw [numeral 0]; exact le_of_lt l),
    fun h => (lt_irrefl _ h).elim⟩

theorem adjacent (l : lt (S i) s) (a : M) :
    ∃ b, J C b (J C a (num 0)) = J C a i ∧ J C b (J C a (num 1)) = J C a (S i) ∧
      (lt (num 0) i → val2 s b = J C a (num 0)) := by
  obtain ⟨v,u,w,m⟩ := moveIndex C l
  exact ⟨C.table.star a v,(C.table.act_intertwine ..).trans (congrArg (J C a) u),
    (C.table.act_intertwine ..).trans (congrArg (J C a) w),
    fun h => (C.table.action_spec ..).trans (congrArg (J C a) (m h))⟩

theorem oneTwo (b : lt (num 2) s) : J C (num 1) (num 1) = num 2 := by
  apply secondExact C (num_lt.mpr (by decide : 1 < 2)) b
  have lo : lt (S (num 1 : M)) (P (S (num 2))) := by
    unfold P
    rw [← numeral 1,← numeral 2,← num_pow]
    exact num_lt.mpr (by decide)
  rw [smallCut lo]
  unfold P
  rw [← numeral 1,← num_pow,← num_pow,← num_add]

theorem consecutive (l : lt (S i) s) (q : lt (num 2) s) :
    Three C (num 0) (J C (num 1) i) (J C (num 1) (S i)) := by
  have one := firstOne C (lt_trans zero_lt_two q)
  have two := oneTwo C q
  have uq : lt (num 1) s := lt_trans (num_lt.mpr (by decide)) q
  have p : Three C (num 0) (num 1) (num 2) := by
    have g := val2_pow (s := s) (zero_le _)
    rw [pow_zero] at g
    exact ⟨num 1,g,one,two⟩
  obtain ⟨v,f,g,_⟩ := moveIndex C l
  let b := C.table.star (num 1) v
  have u : J C b (num 1) = J C (num 1) i :=
    (congrArg (J C b) one.symm).trans
      ((C.table.act_intertwine ..).trans (congrArg (J C (num 1)) f))
  have w : J C b (num 2) = J C (num 1) (S i) :=
    (congrArg (J C b) two.symm).trans
      ((C.table.act_intertwine ..).trans (congrArg (J C (num 1)) g))
  have u₀ : J C b (num 0) = num 0 := by
    have enough : le (num 1) (val2 s b) := by
      unfold b
      rw [C.table.action_spec]
      exact le_trans (.inr one.symm) (C.table.act_mono (zero_le _))
    exact (C.table.fixed_iff (le_of_lt uq)).mpr enough (num 0) zero_lt_one
  have h := p.move b
  rwa [u₀,u,w] at h

#print axioms consecutive
end LTF.GROWTH.Small
