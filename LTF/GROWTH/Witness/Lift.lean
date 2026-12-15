import LTF.GROWTH.Witness.Short
import LTF.TOP3.OrbitCoordinate

/-! A copy of the entire lower path above a prescribed column.
Only the two rows in the original trial are used to transport it. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
variable {M Y : Type} [Ops M] [IsPA M] {s t h H l r x i k : M} {T : Table s t}
  {L : Series T h H l} {P : Slots T h Y} {C D C' D' : M → M}

theorem shorten (e : Edge T h H C D) (b : le r H)
    (a : ∀ j, le j r → C' j = C j) (d : ∀ j, le j r → D' j = D j) :
    Edge T (num 0) r C' D' := by
  have changed {E F : M → M} (f : Front s h H E) (same : ∀ j, le j r → F j = E j) :
      Front s (num 0) r F := by
    refine ⟨by rw [same r (le_refl _)]; exact f.bound b,?_,zero_le _⟩
    intro i k z v
    rw [same i (le_trans (le_of_lt z) v),same k v]
    exact f.inc z (le_trans v b)
  refine ⟨changed e.src a,changed e.dst d,?_,?_⟩
  · rw [a r (le_refl _),d _ (zero_le _)]
    exact e.before b (zero_le _)
  intro m hm
  obtain ⟨q,w⟩ := e.atPos m (lt_of_lt_of_le hm b)
  refine ⟨q,?_,?_,?_⟩
  · rw [a _ (zero_le _)]
    exact w.row
  · intro j hj
    have v := le_trans hj (le_of_lt hm)
    rw [a j v,d j v]
    exact w.agree _ hj
  · rw [d m (le_of_lt hm),d _ (succ_le_of_lt hm)]
    exact w.guard

namespace Ramp
variable (R : Ramp L x)
include R

theorem ltH : lt R.r H := lt_of_lt_of_le (lt_succ_self _) (.inr R.last)

theorem leH : le R.r H := le_of_lt R.ltH

private theorem anchorEdge (v : Pinned L P) :
    Edge T (num 0) H R.B v.point.col := by
  have gap : Edge T (num 0) H R.B (L.col v.point.time) := by
    rcases zero_le v.point.time with b|b
    · exact R.edge.trans (shorten (L.edge _ _ b v.point.bound)
        (le_refl _) (fun _ _ => rfl) (fun _ _ => rfl))
    rw [← b]
    exact R.edge
  have live := v.point.front.top
  rw [v.col] at live
  have e := gap.map (j := v.src) live
  refine shorten e (le_refl _) ?_ (fun j _ => congrFun v.col j)
  intro j b
  exact (v.row.fix _ (lt_of_le_of_lt (gap.src.mono b (le_refl _)) R.anchor)).symm

private theorem cover (v : Pinned L P) :
    le (L.col (num 0) (num 0)) (v.point.col R.r) := by
  have v0 : le (L.col (num 0) (num 0)) (L.col v.point.time (num 0)) := by
    rcases zero_le v.point.time with b|b
    · exact le_of_lt ((L.edge _ _ b v.point.bound).before (zero_le _) (zero_le _))
    rw [← b]
    exact le_refl _
  rw [v.col]
  have f := L.front _ v.point.bound
  exact le_trans v0 (le_trans (f.mono (zero_le _) R.leH)
    (T.act_ge (le_of_lt (f.bound R.leH)) v.src))

noncomputable def path (q i : M) := image T q (track s R.r R.W i)

theorem ladder (v : Pinned L P) (a : Edge T h H C v.point.col) :
    ∃ q, lt q (pow (num 2) s) ∧
      Edge T (num 0) R.r C (R.path q (num 0)) ∧
      ∀ i k, lt i k → le k x → Edge T (num 0) R.r (R.path q i) (R.path q k) := by
  obtain ⟨q,z⟩ := (R.anchorEdge v).atPos R.r R.ltH
  refine ⟨q,z.row.small,shorten a R.leH (fun _ _ => rfl) ?_,?_⟩
  · intro j hj
    unfold path image
    rw [R.first j hj,z.agree j hj]
  intro i k b c
  apply (R.chain.along b c).map
  have l := lt_of_lt_of_le (R.below _ c) (R.cover v)
  exact lt_of_le_of_lt (T.act_mono (le_of_lt l)) (lt_of_le_of_lt z.guard
    (v.point.front.bound (.inr R.last)))

end Ramp
#print axioms Ramp.ladder
end LTF.GROWTH.Witness
