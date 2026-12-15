import LTF.GROWTH.Small.Cover

/-! The test on the projected successor encodes the entire interval
of normalized coefficients at once. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

def Window (n t a : M) := PowDiv t (S a) ∧ lt (P t) (cut (add t n) (S a))

theorem windowStart (r : lt (add t n) s) (h : Window n t a) :
    le t (J C a (num 0)) ∧ lt (J C a (num 0)) (add t n) := by
  rw [firstValue]
  refine ⟨(val2_spec (le_trans (le_add_right ..) (le_of_lt r)) _).mpr h.1,?_⟩
  apply Classical.byContradiction
  intro bad
  have z := (cutZero ..).mpr ((val2_spec (le_of_lt r) (S a)).mp (le_of_not_lt bad))
  exact not_lt_zero _ (z ▸ h.2)

theorem windowEnd (r : lt (add t (S d)) s) (h : Window (S d) t a) :
    le (add t (S d)) (J C a d) := by
  obtain ⟨p,_⟩ := windowStart C r h
  apply le_of_not_lt
  intro f
  rw [add_succ] at f r
  have top := lt_trans (lt_succ_self _) r
  have gap : le (J C a (add (num 0) d)) (add t d) := by
    rw [zero_add]
    exact lt_succ.mp f
  have zero := filled C p gap top
  have bounded : le (S (cut t a)) (P t) := succ_le_of_lt (cutBound ..)
  have low : lt (S (cut t a)) (P (S (add t d))) := lt_of_le_of_lt bounded
    (pow_lt_pow_two (lt_succ.mpr (le_add_right ..)))
  have high := h.2
  rw [add_succ] at high
  have eq : cut (S (add t d)) (S a) = S (cut t a) := by
    exact (cutEqLeft (zero.trans
      (smallCut (lt_trans (lt_succ_self _) low)).symm) (num 1)).trans (smallCut low)
  rw [eq] at high
  exact not_lt_of_le bounded high

theorem initialCross (h : Window n t a) (r : lt (add t n) s)
    (q : lt (num 1) n) (start : le (add t n) (J C a (num 1)))
    (nonmax : add (cut (add t n) (S a)) (P t) ≠ P (add t n)) :
    ∃ x y, Three C x y n ∧ lt t (J C a x) ∧ lt (J C a x) (add t n) ∧
      le (add t n) (J C a y) := by
  obtain ⟨z,v⟩ := windowStart C r h
  have u := lt_add_of_pos_right t (lt_trans zero_lt_one q)
  exact ⟨_,_,twoAt C q (lt_of_le_of_lt (le_add_left ..) r),
    z.resolve_right (fun e => nonmax (secondBits C u (le_of_lt r) e.symm start)),v,start⟩

theorem crossing (h : Window n t a) (r : lt (add t n) s) (q : lt (num 1) n)
    (covers : Covers C n)
    (nonmax : add (cut (add t n) (S a)) (P t) ≠ P (add t n)) :
    ∃ x y, Three C x y n ∧ lt t (J C a x) ∧ lt (J C a x) (add t n) ∧
      le (add t n) (J C a y) := by
  by_cases b : le (add t n) (J C a (num 1))
  · exact initialCross C h r q b nonmax
  obtain ⟨d,rfl⟩ := pos_is_succ (lt_trans zero_lt_one q)
  have df : Definable (fun z => le (add t (S d)) (J C a z)) := by small_def
  obtain ⟨j,jh,least⟩ := least_hit df (windowEnd C r h)
  have jd : le j d := le_of_not_lt fun e => least d e (windowEnd C r h)
  have start : lt (num 1) j := by
    apply Classical.byContradiction
    intro bad
    exact b (le_trans jh (C.table.act_mono (le_of_not_lt bad)))
  obtain ⟨z,rfl⟩ := pos_is_succ (lt_trans zero_lt_one start)
  have pos : lt (num 0) z := by
    rcases zero_le z with g|g
    · exact g
    rw [← g,← numeral 0] at start
    exact (lt_irrefl _ start).elim
  obtain ⟨x,y,xp,xz,zy,_,row⟩ := covers z pos (lt_succ.mpr jd)
  obtain ⟨u,f⟩ := windowStart C r h
  refine ⟨x,y,row,lt_of_le_of_lt u (C.table.act_strict (lt_trans f r) xp),
    Classical.byContradiction (fun bad => least x (lt_succ.mpr xz) (le_of_not_lt bad)),
    le_trans jh (C.table.act_mono (succ_le_of_lt zy))⟩

#print axioms crossing
end LTF.GROWTH.Small
