import LTF.GROWTH.Square

/-! Choice of the largest scale with Nb ≤ k − 2.  The cost d is
the number of auxiliary rows used for one edge.  It is fixed before
the threshold, whereas k varies above the threshold. -/
namespace LTF.GROWTH.Scale
open LTF.A.Model

variable {M : Type} [Ops M]

def cutoff (W b : M) := S (S (mul (mul W W) b))

def limit (m b : M) := S (S (mul (size m) b))

structure Selected (k b d m : M) : Prop where
  large : le (num 32) (size m)
  covers : lt b (size m)
  room : le (mul k d) (pow (num 2) (size m))
  index : lt (S (mul (size m) b)) k
  maximal : lt k (limit (S m) b)

variable [IsPA M] {m k b W d x y N : M}

private theorem liftTwo (h : le x y) : le (S (S x)) (S (S y)) :=
  succ_le_of_lt (succ_lt_succ (lt_succ.mpr h))

private theorem lower (h : le (num 32) W) : le (num 2) W :=
  le_trans (.inl (num_lt.mpr (show 2 < 32 by decide))) h

theorem bracket (bw : lt (num 0) b) (big : le (num 32) W)
    (hk : le (cutoff W b) k) :
    ∃ m, le (limit m b) k ∧ lt k (limit (S m) b) := by
  let P := fun i => lt k (limit i b)
  have dp : Definable P := by
    unfold P limit size
    definable
  have top : P k := by
    have a := lt_of_lt_of_le (above k) (le_mul_of_pos_right _ bw)
    exact lt_trans a (lt_trans (lt_succ_self _) (lt_succ_self _))
  obtain ⟨j,over,minimal⟩ := E.Coded.PAQuery.least_hit dp top
  rcases zero_or_succ j with rfl | ⟨i,rfl⟩
  · have w := lower big
    have two : le (num 2) (mul W W) :=
      le_trans w (le_mul_of_pos_right _ (lt_of_lt_of_le zero_lt_two w))
    unfold P limit at over
    rw [base] at over
    exact False.elim (not_lt_of_le (le_trans (liftTwo (mul_le_mul_right two b)) hk) over)
  exact ⟨i,le_of_not_lt (minimal i (lt_succ_self _)),over⟩

private theorem aboveWidth (hk : le (cutoff W b) k)
    (over : lt k (limit (S m) b)) : lt W (size m) := by
  unfold limit at over
  rw [square] at over
  rcases lt_trichotomy W (size m) with ok | eq | low
  · exact ok
  · rw [← eq] at over
    exact False.elim (not_lt_of_le hk over)
  have bound := liftTwo (mul_le_mul_right (monotoneProduct (.inl low) (.inl low)) b)
  exact False.elim (not_lt_of_le (le_trans bound hk) over)

/-- The next scale is N².  Its failure forces k ≤ 2N³, so k edges
cost at most 2N⁴. -/
private theorem budget (hi : le (num 32) N) (bn : le b N) (dn : le d N)
    (over : lt k (S (S (mul (mul N N) b)))) :
    le (mul k d) (mul (mul (mul (mul N N) N) N) (num 2)) := by
  let cube := mul (mul N N) N
  have pos := lt_of_lt_of_le zero_lt_two (lower hi)
  have pos3 : lt (num 0) cube := mul_pos (mul_pos pos pos) pos
  have hk : le k (S cube) := le_trans (lt_succ.mp over)
    (succ_le_of_lt (lt_succ.mpr (mul_le_mul_left bn _)))
  have spare : le (S cube) (add cube cube) :=
    succ_le_of_lt (lt_add_of_pos_right _ pos3)
  have c := monotoneProduct (le_trans hk spare) dn
  rw [add_mul,← mul_two] at c
  exact c

/-- One explicit threshold works for the entire interval of inputs. -/
theorem select (bw : lt (num 0) b) (big : le (num 32) W)
    (wb : le b W) (wd : le d W) (hk : le (cutoff W b) k) :
    ∃ m, Selected k b d m := by
  obtain ⟨m,ok,over⟩ := bracket bw big hk
  have w := aboveWidth hk over
  have hi := le_trans big (.inl w)
  have bN := lt_of_le_of_lt wb w
  have dN := lt_of_le_of_lt wd w
  have idx := lt_of_lt_of_le (lt_succ_self (S (mul (size m) b))) ok
  refine ⟨m,hi,bN,?_,idx,over⟩
  unfold limit at over
  rw [square] at over
  exact le_trans (budget hi (.inl bN) (.inl dN) over) (capacity hi)

theorem Selected.below {s t : M} (h : Selected k b d m)
    (a : Least (S (mul (size m) b)) s) (q : Least k t) : lt s t :=
  a.strict q h.index

#print axioms bracket
#print axioms select
#print axioms Selected.below
end LTF.GROWTH.Scale
