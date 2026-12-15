import LTF.GROWTH.Small.Slots

/-! The first mark must already be later than the original column.
Even a zero request is given one paid edge. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (Edge image)
variable {C} {A F : M → M} {K D : M}

theorem Ladder.floor (a : Ladder n F) : le n (F n) := by
  have f := a.graph
  apply reach (P := fun i => le i (F i)) (by small_def) (zero_le _) _ (le_refl n)
  intro i l u
  exact le_trans (succMono u) (succ_le_of_lt (a.step _ l).rise)

theorem firstPaid (a : Ladder (tip (reserve H l)) F)
    (b : lt (F (S (S (reserve H l)))) (P i)) (big : le (num 32) (P i)) :
    le (Scale.cost H) (P (P i)) := by
  have v := le_trans a.before.floor (le_of_lt b)
  have d := reserveEnough H l
  have x := le_trans (le_add_left ..) d
  have one : le (S (reserve H l)) (S (S (reserve H l))) := le_of_lt (lt_succ_self _)
  have z := le_trans one v
  have w := le_trans (le_of_lt (lt_succ_self _)) z
  exact le_trans (Scale.monotoneProduct (le_trans x w)
    (le_trans (succMono (firstBound d)) z)) (scaleCapacity big)

theorem paid (p : le (mul k (Scale.cost H)) n) (q : le (Scale.cost H) n) :
    ∃ m, lt (num 0) m ∧ le k m ∧ le (mul m (Scale.cost H)) n := by
  rcases zero_le k with h|h
  · exact ⟨k,h,le_refl _,p⟩
  exact ⟨num 1,zero_lt_one,by rw [← h]; exact zero_le _,by rw [one_mul]; exact q⟩

theorem Spine.prefixEdge (g : Spine C r K A) (b : le (add H (Scale.delta H)) r)
    (hp : lt (num 0) H) (p : lt (num 1) s) (q : lt (num 0) k)
    (h : Trail (Follows C A H) k (num 0) D) (l : lt (J C D (A r)) s) :
    Edge C.table (num 0) H A (image C.table D A) := by
  obtain ⟨F,f,a,d,low,t⟩ := g.passage b h l
  have e := g.along (firstBound b) hp p f (fun _ z => lt_of_le_of_lt (low _ z)
    (earlier C l (g.mono (firstBound b) (le_of_lt (belowTip _))))) t q (le_refl k)
  rw [a,d] at e
  exact edgeCongr e
    (fun _ r => C.table.atZero (le_of_lt (g.bound (le_trans r (firstBound b)))))
    (fun _ _ => rfl)

#print axioms firstPaid
#print axioms Spine.prefixEdge
end LTF.GROWTH.Small
