import LTF.LT1.Projection

/-! Adapted from LTF/E/OrbitAction.lean and CheckedAction.lean at 96b2720. The LT1 versions of the
table and visit proofs form a separate dependency of Geometry. They
can be replaced together once the E3 modules elaborate directly. -/

/-! Strict increase until saturation and transport of fixed cuts. -/
namespace LTF.LT1.Certified.Table
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {R : Type} [Ops R] [IsPA R] {s M q a i j r x : R} (T : Table s M)

/-- One bit above the current valuation there are only two possible
projected states. Every nonzero one has the same representative. -/
private theorem half (h : Tail s q (S r)) (d : PowDiv r x)
    (nz : T.star q x ≠ num 0) : T.star q x = T.star q (pow (num 2) r) := by
  rcases split_half d with e | ⟨t,e⟩
  · exact (nz ((T.tail_zero h x).mpr e)).elim
  · rw [e]
    exact T.restart q _ ((T.tail_zero h _).mpr ⟨t,rfl⟩) _

private theorem repeat_zero (q a : R) (hi : le i s)
    (h : T.projectedRow q a (pow (num 2) i) =
      T.projectedRow q a (pow (num 2) (S i))) :
    T.projectedRow q a (pow (num 2) i) = num 0 := by
  obtain ⟨t,ht⟩ := tail_exists hi
  have e : add (pow (num 2) i) t = pow (num 2) s := (add_comm ..).trans ht
  have z : T.projectedRow q a (num 0) = num 0 := by rw [projectedRow,T.zero,T.zero]
  have f : T.projectedRow q a (pow (num 2) s) = num 0 := by
    rw [projectedRow,T.period,T.zero]
  have g := advance _ (T.projected_def q a) (T.projected_step q a) h t
  rw [two_pow_succ,add_assoc,e,add_comm _ (pow (num 2) s)] at g
  have k := advance _ (T.projected_def q a) (T.projected_step q a)
    (f.trans z.symm) (pow (num 2) i)
  rw [zero_add] at k
  exact k.symm.trans (g.symm.trans f)

private theorem act_succ (h : lt (T.action a i) s) :
    le (S (T.action a i)) (T.action a (S i)) := by
  have hi : le i s := by
    apply le_of_not_lt
    intro bad
    rw [T.action_full (le_of_lt bad) a] at h
    exact lt_irrefl _ h
  obtain ⟨q,hq⟩ := tail_exists (succ_le_of_lt h)
  have nz : T.star q (T.star a (pow (num 2) i)) ≠ num 0 := by
    intro bad
    have e := (val2_spec (succ_le_of_lt h) _).mpr ((T.tail_zero hq _).mp bad)
    exact not_lt_of_le e (lt_succ_self (T.action a i))
  apply (val2_spec (succ_le_of_lt h) (T.star a (pow (num 2) (S i)))).mpr
  apply (T.tail_zero hq _).mp
  apply Classical.byContradiction
  intro nz'
  have v := T.action_bound a i
  have l := (val2_spec v (T.star a (pow (num 2) i))).mp (le_refl _)
  have u := (val2_spec v (T.star a (pow (num 2) (S i)))).mp
    (T.act_mono (a := a) (le_of_lt (lt_succ_self i)))
  exact nz (T.repeat_zero q a hi ((T.half hq l nz).trans (T.half hq u nz').symm))

theorem act_strict (h : lt (T.action q i) s) (hij : lt i j) :
    lt (T.action q i) (T.action q j) :=
  lt_of_lt_of_le (lt_succ_self _) (le_trans (T.act_succ h)
    (T.act_mono (succ_le_of_lt hij)))

/-- Every row strictly inside a dyadic tail has period at most half
the length of the tail. -/
private theorem inside_tail (h : Tail s q (S i)) (lo : lt q a)
    (hi : lt a (pow (num 2) s)) : T.star a (pow (num 2) i) = num 0 := by
  obtain ⟨j,_,z,b⟩ := T.ordinary_period hi
  apply (z _).mpr
  apply powDiv_pow.mpr
  apply lt_succ.mp
  apply Classical.byContradiction
  intro bad
  have v := lt_of_lt_of_le (add_lt_add_right lo (pow (num 2) (S i)))
    (add_le_add_left (pow_le_pow_two (le_of_not_lt bad)) a)
  rw [show add q (pow (num 2) (S i)) = pow (num 2) s from h] at v
  exact not_lt_of_le b v

private theorem fixed_bit (hi : le (S i) s) (hf : T.action a i = i) :
    PowDiv (S i) a := by
  obtain ⟨q,hq⟩ := tail_exists hi
  apply (T.tail_zero hq a).mp
  rcases T.rise (tail_lt hq) a with z | lo
  · exact z
  have k := T.inside_tail hq lo (T.star_lt _ _)
  have d := (T.tail_kill hq (le_of_lt lo) (T.star_lt _ _)).2
  have f : T.star q (T.star a (pow (num 2) i)) = num 0 := by
    rw [T.ld, T.tail_linear hq _ (two_pow_pos _) (pow_lt_pow_two (lt_succ_self i)),
      T.restart _ q d, k]
  have bad : le (S i) (T.action a i) := (val2_spec hi _).mpr ((T.tail_zero hq _).mp f)
  rw [hf] at bad
  exact (not_lt_of_le bad (lt_succ_self i)).elim

private theorem bit_fixed (hi : le (S i) s) (d : PowDiv (S i) a) :
    T.action a i = i := by
  apply le_antisymm _ (T.act_ge (le_trans (le_of_lt (lt_succ_self _)) hi) _)
  apply le_of_not_lt
  intro bad
  obtain ⟨q,hq⟩ := tail_exists hi
  have f := (val2_spec hi (T.star a (pow (num 2) i))).mp (succ_le_of_lt bad)
  have k := (T.tail_zero hq _).mpr f
  rw [T.ld, (T.tail_zero hq _).mpr d, T.unit (T.star_lt _ _)] at k
  exact not_lt_of_le (powDiv_pow.mp ((T.tail_zero hq _).mp k)) (lt_succ_self i)

theorem fixed_iff (hi : le i s) :
    (∀ j, lt j i → T.action q j = j) ↔ le i (val2 s q) := by
  rw [val2_spec hi]
  constructor
  · intro hf
    rcases zero_le i with pos|z
    · obtain ⟨k,rfl⟩ := pos_is_succ pos
      exact T.fixed_bit hi (hf k (lt_succ_self k))
    · rw [← z]
      exact powDiv_base q
  · intro d j hj
    exact T.bit_fixed (le_trans (succ_le_of_lt hj) hi) (d.down (succ_le_of_lt hj))

theorem fix_lift (hi : le i s) (hf : ∀ j, lt j i → T.action q j = j)
    (p j : R) (hj : lt j (T.action p i)) : T.action (T.star p q) j = j := by
  have v := (T.fixed_iff hi).mp hf
  have d : le (T.action p i) (val2 s (T.star p q)) := by
    rw [T.action_spec]
    exact T.act_mono v
  exact (T.fixed_iff (T.action_bound p i)).mpr d j hj

end LTF.LT1.Certified.Table

/-! The predicate used by a cell is the unsaturated part of the
action. The missing value of a saturated entry is the table level. -/
namespace LTF.LT1.Certified
open LTF.A.Model
open LTF.E.Coded.PAQuery

variable {R : Type} [Ops R] [IsPA R] {s M : R}

namespace Table
variable (T : Table s M)

theorem graph {q : R} (hq : lt q (pow (num 2) s)) (i j : R) :
    Act s M q i j ↔ lt i s ∧ lt j s ∧ T.action q i = j := by
  let x := T.star q (pow (num 2) i)
  constructor
  · rintro ⟨hi,z,e,hj,a,b⟩
    have eq : x = z := (T.star_def hq (pow_lt_pow_two hi) _).mp e
    subst z
    have l : le j (val2 s x) := (val2_spec (le_of_lt hj) x).mpr a
    have u : ¬ lt j (val2 s x) :=
      fun h => b ((val2_spec (succ_le_of_lt hj) x).mp (succ_le_of_lt h))
    exact ⟨hi,hj,le_antisymm (le_of_not_lt u) l⟩
  · rintro ⟨hi,hj,e⟩
    change val2 s x = j at e
    refine ⟨hi,x,(T.star_def hq (pow_lt_pow_two hi) _).mpr rfl,hj,
      (val2_spec (le_of_lt hj) x).mp (.inr e.symm),?_⟩
    intro bad
    have u := (val2_spec (succ_le_of_lt hj) x).mpr bad
    rw [e] at u
    exact not_lt_of_le u (lt_succ_self j)

theorem atZero {i : R} (hi : le i s) : T.action (num 0) i = i := by
  unfold action
  rcases hi with h|rfl
  · rw [T.unit (pow_lt_pow_two h)]
    exact val2_pow (le_of_lt h)
  · rw [T.period]
    exact le_antisymm (val2_bound ..) ((val2_spec (le_refl _) _).mpr (powDiv_zero _))

noncomputable def laws : ActionLaws s M where
  act := T.action
  star := T.star
  act_def := T.graph
  star_def := T.star_def
  star_lt := T.star_lt
  act_mono := T.act_mono
  act_strict := T.act_strict
  act_ge := T.act_ge
  act_zero := T.atZero
  act_intertwine := T.act_intertwine
  fix_lift := T.fix_lift

end Table
open D.Internal (Window)
open D.Internal.Supply (Fields tableOK)
open Laver.Arith (Form Term)

theorem table_of_check {n : Nat} (σ : Fin n → R) (f : Fields n)
    (h : sat σ f.checked) : Checked.Spec (val σ f.w.s) (val σ f.w.M) := by
  rw [Fields.checked,sat_and,Fields.common,sat_and] at h
  have t := h.1.2
  simp only [Fields.facts,sat_and] at t
  have u := t.2.1
  simp only [tableOK,sat_and] at u
  exact Checked.sat_cert σ f.w.s f.w.M u.2.1 u.2.2.2

end LTF.LT1.Certified
