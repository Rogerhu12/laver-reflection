import LTF.GROWTH.Small.March

/-! Convert the path of row names to edges, using only the final
upper bound. The transported witnesses are rows of the original table. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (Edge image)
variable {C} {A : M → M} {K : M}

theorem Follows.next (f : Follows C A H x y) (e : Edge C.table (num 0) H A (target A H))
    (b : lt (J C y (A H)) s) :
    Edge C.table (num 0) H (image C.table x A) (image C.table y A) := by
  have v : lt (J C x (target A H H)) s := by rw [← f _ (le_refl _)]; exact b
  exact edgeCongr (e.map v) (fun _ _ => rfl) (fun i hi => (f i hi).symm)

theorem Follows.increase (f : Follows C A H x y)
    (e : Edge C.table (num 0) H A (target A H)) :
    le (J C x (A H)) (J C y (A H)) := by
  rw [f _ (le_refl _)]
  exact C.table.act_mono (le_of_lt (e.before (le_refl _) (le_refl _)))

theorem Spine.passage (g : Spine C r K A) (b : le (add H (Scale.delta H)) r)
    (h : Trail (Follows C A H) k (num 0) w) (l : lt (J C w (A r)) s) :
    ∃ F : M → M, Definable₂ (fun i u => F i = u) ∧ F (num 0) = num 0 ∧ F k = w ∧
      (∀ i, le i k → le (J C (F i) (A H)) (J C w (A H))) ∧
      ∀ i, lt i k → Edge C.table (num 0) H (image C.table (F i) A)
        (image C.table (F (S i)) A) := by
  obtain ⟨F,f,z,u,v⟩ := h.stream
  have edge := g.edge b
  have d := graphComp f (definableJRow C (A H))
  have bound : ∀ i, le i k → le (J C (F i) (A H)) (J C w (A H)) := by
    intro i hi
    rw [← u]
    exact climb d hi (le_refl k) (fun _ b => (v _ b).increase edge)
  refine ⟨F,f,z,u,bound,fun i h => (v i h).next edge ?_⟩
  exact lt_of_le_of_lt (bound _ (succ_le_of_lt h)) (earlier C l
    (g.mono (firstBound b) (le_of_lt (belowTip _))))

#print axioms Spine.passage
end LTF.GROWTH.Small
