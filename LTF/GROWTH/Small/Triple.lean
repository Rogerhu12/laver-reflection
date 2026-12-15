import LTF.GROWTH.Small.Stretch

/-! A three-point row and its simultaneous transport. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem translation (room : lt (add t d) s) (f : Hurdle C t d)
    (e : S a = P t) (l : le j (P d)) :
    ev C (S (add t d)) a j = mul (P t) j := by
  apply reach (P := fun i => ev C (S (add t d)) a i = mul (P t) i)
    (by small_def) (by rw [evZero,mul_zero]) _ l
  intro i b ih
  have td := succ_le_of_lt room
  rcases zero_le i with pos|z
  · rw [evStep C td,ih,e]
    exact linearBlock C room f pos b
  rw [← z,← numeral 0,mul_one,evOne C td,e]
  exact smallCut (pow_lt_pow_two (lt_succ.mpr (le_add_right ..)))

theorem stretch (room : lt (add t d) s) (f : Hurdle C t d) : Stretch C t d := by
  intro a h i l
  have e := translation C room f h (pow_le_pow_two l)
  rw [show mul (P t) (P i) = P (add t i) from (pow_add ..).symm] at e
  exact exactImage C (succ_le_of_lt room) e (lt_succ.mpr (add_le_add_left l _))

def Three (x y z : M) := ∃ a, val2 s a = x ∧ J C a x = y ∧ J C a y = z

variable {C}
theorem Three.move (h : Three C x y z) (b : M) : Three C (J C b x) (J C b y) (J C b z) := by
  obtain ⟨a,p,u,v⟩ := h
  refine ⟨C.table.star b a,?_,?_,?_⟩
  · rw [C.table.action_spec,p]
  · exact (C.table.act_intertwine ..).trans (congrArg (J C b) u)
  exact (C.table.act_intertwine ..).trans (congrArg (J C b) v)

theorem threeOfStretch (h : Stretch C t t) (u : lt (num 0) t) :
    Three C (num 0) t (add t t) := by
  obtain ⟨a,e⟩ := pos_is_succ (two_pow_pos t)
  have q : val2 s a = num 0 := by
    apply le_antisymm _ (zero_le _)
    apply le_of_not_lt
    intro l
    have lo := le_trans (succ_le_of_lt l) (val2_bound ..)
    obtain ⟨b,r⟩ := (val2_spec lo a).mp (succ_le_of_lt l)
    obtain ⟨v,d⟩ := pow_multiple (succ_le_of_lt u)
    rw [r,d,← numeral 0,show pow (num 2 : M) (num 1) = num 2 from (num_pow 2 1).symm] at e
    exact oddEven b v e.symm
  exact ⟨a,q,(h _ e.symm _ (zero_le _)).trans (add_zero _),h _ e.symm _ (le_refl _)⟩

#print axioms stretch
#print axioms threeOfStretch
end LTF.GROWTH.Small
