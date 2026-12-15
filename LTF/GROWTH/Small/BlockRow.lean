import LTF.GROWTH.Small.Stride

/-! On an aligned block each successive nonzero entry in the short
row advances by the block width. We only need the open interval. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem blockRow (q : lt (num 1) (P i)) (cover : Covers C (P i))
    (room : lt (mul (P i) (P i)) s) (d : PowDiv i t)
    (h : Block (P i) t b) (e : S y = add b (P t))
    (pos : lt (num 0) u) (low : lt u (P (P i))) :
    ev C (top (P i)) y u = add b (mul (P t) u) := by
  have ls := succ_le_of_lt room
  have high {x : M} (v : lt x (P (P i))) :
      lt (add b (mul (P t) x)) (P (top (P i))) :=
    lt_trans (h.small v) (pow_lt_pow_two (lt_succ_self _))
  by_cases ex : t ≠ num 0 ∨ b ≠ num 0
  · let R := fun x => lt (num 0) x → ev C (top (P i)) y x = add b (mul (P t) x)
    have df : Definable R := by unfold R; small_def
    refine reach (n := u) df (fun z => (lt_irrefl _ z).elim) ?_ (le_refl _) pos
    intro x xu ih _
    have z := lt_of_le_of_lt (succ_le_of_lt xu) low
    rcases zero_le x with p|p
    · rw [evStep C ls,ih p,e]
      exact stride C q cover room d h ex p z
    rw [← p,← numeral 0] at z ⊢
    have o := high z
    rw [mul_one] at o
    rw [evOne C ls,e,mul_one,smallCut o]
  have et : t = num 0 := Classical.byContradiction fun z => ex (.inl z)
  have eb : b = num 0 := Classical.byContradiction fun z => ex (.inr z)
  have r := high low
  rw [et,eb,show P (num 0 : M) = num 1 from pow_zero _,zero_add] at e r ⊢
  rw [one_mul] at r ⊢
  have ey : y = num 0 := succ_inj (e.trans (numeral 0))
  rw [ey,evUnit C ls,smallCut r]

#print axioms blockRow
end LTF.GROWTH.Small
