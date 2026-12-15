import LTF.GROWTH.Small.Leap

/-! Coverage of internal intervals by three-point rows. When the
scale is squared, the last subinterval is filled by dyadic translations. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

def Straddles (n x : M) :=
  ∃ i j, lt (num 0) i ∧ le i x ∧ lt x j ∧ le j n ∧ Three C i j n

def Covers (n : M) := ∀ x, lt (num 0) x → lt (S x) n → Straddles C n x

def Multiplies (n a : M) := ∀ x, le x n → J C a x = mul n x

def Scaling (n : M) := ∀ a, S (S a) = P n → Multiplies C n a

theorem rightCover (h : PowDiv i u) (b : lt (num 0) u)
    (e : n = add u (P i)) (high : lt n s) (lo : le u x) (small : lt (S x) n) :
    Straddles C n x := by
  let R := fun j => ∀ v, PowDiv j v → lt (num 0) v → n = add v (P j) →
      le v x → Straddles C n x
  have d : Definable R := by
    unfold R Straddles Three
    small_def
  refine induction_on i d ?_ ?_ u h b e lo
  · intro v _ _ p q
    rw [p,show P (num 0 : M) = num 1 from pow_zero _] at small
    exact (not_lt_of_le (succMono q) small).elim
  intro j ih v hv p r low
  by_cases t : lt x (add v (P j))
  · have l : le (add v (P j)) n := by
      rw [r]
      exact add_le_add_left (pow_le_pow_two (le_of_lt (lt_succ_self _))) _
    exact ⟨_,_,p,low,t,l,dyad C (fun y _ => shift C y) hv r high⟩
  exact ih _ (plusDiv j (hv.down (le_of_lt (lt_succ_self _))))
    (lt_trans p (lt_add_of_pos_right _ (two_pow_pos _)))
    (by rw [r,add_assoc,two_pow_succ]) (le_of_not_lt t)

theorem liftCover (mulRow : Multiplies C n a) (cover : Covers C n)
    (h : lt (num 0) n) (q : lt (num 0) y) (r : lt (S y) n)
    (lo : le (mul n y) x) (hi : lt x (mul n (S y))) :
    Straddles C (mul n n) x := by
  obtain ⟨i,j,p,b,c,g,w⟩ := cover y q r
  have u := w.move a
  rw [mulRow i (le_trans b (le_of_lt (lt_trans (lt_succ_self y) r))),
    mulRow j g,mulRow n (le_refl _)] at u
  exact ⟨_,_,mul_pos h p,le_trans (mul_le_mul_left b n) lo,
    lt_of_lt_of_le hi (mul_le_mul_left (succ_le_of_lt c) n),mul_le_mul_left g n,u⟩

theorem lowTriple (q : lt (num 1) n) (big : lt (mul n n) s)
    (z : S (S a) = P n) (row : Multiplies C n a) :
    Three C (num 1) n (mul n n) := by
  have upper := lt_of_le_of_lt (le_mul_of_pos_right n (lt_trans zero_lt_one q)) big
  have u : add a (P (num 1)) = P n := by
    rw [show P (num 1 : M) = S (num 1) from (num_pow 2 1).symm.trans (numeral 1),add_succ]
    exact z
  have p := lt_add_of_pos_right a (two_pow_pos (num 1))
  rw [u] at p
  have g := leading q (le_of_lt upper) (x := a) (by rw [smallCut p,u])
  exact ⟨a,g,(row _ (le_of_lt q)).trans (mul_one _),row _ (le_refl _)⟩

#print axioms liftCover
end LTF.GROWTH.Small
