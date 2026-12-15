import LTF.GROWTH.Small.Jump

/-! If a strictly increasing unsaturated action spans an interval
of exactly the same length, every bit in the target interval is zero. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked

theorem succMono (h : le x y) : le (S x) (S y) :=
  add_le_add_right h (num 1)

theorem succLower (h : le (S x) (S y)) : le x y :=
  le_of_not_lt (fun t => not_lt_of_le h (succ_lt_succ t))

theorem cutValEquiv (h : le r s) (x : M) : val2 r (cut r x) = val2 r x := by
  apply le_antisymm
  · apply (val2_spec (val2_bound ..) _).mpr
    exact (cutEven (val2_bound ..)).mp ((val2_spec (val2_bound ..) _).mp (le_refl _))
  · apply (val2_spec (val2_bound ..) _).mpr
    exact (cutEven (val2_bound ..)).mpr ((val2_spec (val2_bound ..) _).mp (le_refl _))

theorem valLift (b : le r s) (p : lt (val2 r x) r) : val2 s x = val2 r x := by
  apply le_antisymm
  · refine le_of_not_lt ?_
    intro h
    have f := (val2_spec (le_trans (succ_le_of_lt p) b) x).mp (succ_le_of_lt h)
    exact not_lt_of_le ((val2_spec (succ_le_of_lt p) x).mpr f) (lt_succ_self _)
  · exact (val2_spec (le_trans (val2_bound ..) b) x).mpr
      ((val2_spec (val2_bound ..) x).mp (le_refl _))

variable (C : Spec s c)

theorem exactImage (b : le r s) (e : ev C r a (P i) = P j) (p : lt j r) :
    J C a i = j := by
  have v := cutValEquiv b (C.table.star a (P i))
  rw [show cut r (C.table.star a (P i)) = P j from e,val2_pow (le_of_lt p)] at v
  exact (valLift b (v ▸ p)).trans v.symm

theorem insideEq (b : le k n) (h : le j (J C a i))
    (u : le (J C a (add i n)) (add j n)) (p : lt (add j n) s) :
    J C a (add i k) = add j k := by
  have lo := lt_of_le_of_lt u p
  have lk := lt_of_le_of_lt (C.table.act_mono (add_le_add_left b i)) lo
  apply le_antisymm _ (le_trans (add_le_add_right h _) (stepGap C lk))
  obtain ⟨t,rfl⟩ := difference b
  rw [← add_assoc,← add_assoc] at u
  rw [← add_assoc] at lo
  exact le_of_not_lt fun bad =>
    not_lt_of_le (le_trans (stepGap C lo) u) (add_lt_add_right bad _)

theorem filled (h : le j (J C a i))
    (u : le (J C a (add i n)) (add j n)) (p : lt (add j n) s) :
    cut (S (add j n)) a = cut j a := by
  have clear (k : M) (b : le k n) : cut (S (add j k)) a = cut (add j k) a := by
    have live := lt_of_le_of_lt (add_le_add_left b j) p
    have e := insideEq C b h u p
    have f := gapBit C (a := a) (i := add i k) (by rw [e]; exact live)
    rw [e] at f
    exact cutLower f (le_of_lt (lt_succ_self _))
  apply reach (P := fun k => cut (S (add j k)) a = cut j a)
    (by small_def) _ _ (le_refl n)
  · rw [clear _ (zero_le _),add_zero]
  intro k b ih
  rw [clear _ (succ_le_of_lt b),add_succ]
  exact ih

#print axioms exactImage
#print axioms filled
end LTF.GROWTH.Small
