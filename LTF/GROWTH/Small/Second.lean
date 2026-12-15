import LTF.GROWTH.Small.First

/-! The first image is the first zero bit. The second is the next
one, if present, with no assertion above the ambient level. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem rebase (l : le j s) (a : M) :
    cut j (C.table.star a (num 1)) = cut j (S a) := evOne C l a

theorem secondLower (b : lt t j) (l : lt j s) (h : add (cut j (S a)) (P t) = P j) :
    J C a (num 0) = t ∧ le j (J C a (num 1)) := by
  have ls := le_of_lt l
  have ts := le_trans (le_of_lt b) ls
  have f : J C a (num 0) = t := (firstValue C _).trans (leading b ls h)
  have z := (val2_spec ts (S a)).mp (.inr (leading b ls h).symm)
  have m := markAt C b l ((cutEven (le_of_lt b)).mpr z) h
  have g := cutLink (le_of_lt (lt_succ_self j)) m
  rw [(cutZero ..).mpr (powDiv_pow.mpr (le_refl j))] at g
  refine ⟨f,?_⟩
  rw [secondValue C (lt_trans (lt_of_le_of_lt (zero_le _) b) l),f]
  apply (evPow C ls ts _).mp
  exact (evCongr C ls ((rebase C ls a).trans (cutCut (le_refl j) _).symm) rfl).trans g

theorem secondExact (b : lt t j) (l : lt j s) (h : add (cut (S j) (S a)) (P t) = P j) :
    J C a (num 1) = j := by
  have ls := succ_le_of_lt l
  have small : lt (cut (S j) (S a)) (P j) := by
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (two_pow_pos t)) (.inr h)
  have e := cutLower small (le_of_lt (lt_succ_self _))
  have low := h
  rw [e] at low
  have f := (secondLower C b l low).1
  have q := (val2_spec (le_of_lt (lt_trans b l)) (S a)).mp
    (.inr ((firstValue C a).symm.trans f).symm)
  rw [secondValue C (lt_trans (lt_of_le_of_lt (zero_le _) b) l),f]
  apply exactImage C ls _ (lt_succ_self _)
  exact (evCongr C ls ((rebase C ls a).trans (cutCut (le_refl _) _).symm) rfl).trans
    (markAt C b l ((cutEven (le_of_lt (lt_trans b (lt_succ_self _)))).mpr q) h)

theorem secondBits (b : lt t j) (l : le j s) (f : J C a (num 0) = t)
    (g : le j (J C a (num 1))) : add (cut j (S a)) (P t) = P j := by
  let R := fun i => lt t i → add (cut i (S a)) (P t) = P i
  have d : Definable R := by unfold R; small_def
  refine reach d (fun h => (not_lt_zero _ h).elim) ?_ (le_refl j) b
  intro i step ih h
  rcases lt_succ.mp h with hi|hi
  · have q := ih hi
    rcases cutDouble i (S a) with p|p
    · have v := secondExact C hi (lt_of_lt_of_le step l) (a := a) (by rw [p,q])
      exact (not_lt_of_le g (by rw [v]; exact step)).elim
    rw [p,add_assoc,add_comm (P i) (P t),← add_assoc,q,two_pow_succ]
  rw [firstValue] at f
  have u := evVal (lt_of_lt_of_le b l) f
  rw [← hi,u,two_pow_succ]

theorem twoAt (u : lt (num 1) j) (l : lt j s) : Three C (num 0) (num 1) j := by
  have low := pow_lt_pow_two u
  obtain ⟨v,hv⟩ := lt_iff_add.mp low
  have e : add (S v) (P (num 1)) = P j := (add_comm ..).trans hv.symm
  have first : add (cut j (S v)) (P (num 1)) = P j := by
    have q := lt_add_of_pos_right (S v) (two_pow_pos (num 1))
    rw [e] at q
    rw [smallCut q,e]
  have t := (secondLower C u l first).1
  have f : PowDiv (num 1) (S v) := (val2_spec (le_of_lt (lt_trans u l)) _).mp
    (.inr ((firstValue C v).symm.trans t).symm)
  refine ⟨v,le_antisymm (le_of_not_lt ?_) (zero_le _),t,secondExact C u l ?_⟩
  · intro k
    have d : le (num 1) (val2 s v) := by rw [numeral 0]; exact succ_le_of_lt k
    exact innerOdd zero_lt_one f d ((val2_spec (val2_bound ..) v).mp (le_refl _))
  have q := lt_add_of_pos_right (S v) (two_pow_pos (num 1))
  rw [e] at q
  rw [smallCut (lt_trans q (pow_lt_pow_two (lt_succ_self _))),e]

#print axioms secondBits
#print axioms twoAt
end LTF.GROWTH.Small
