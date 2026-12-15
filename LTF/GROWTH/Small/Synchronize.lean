import LTF.GROWTH.Small.Repeat

/-! The same shifted row transports both marked columns and every
column of the even-spaced chain. It fixes the entire initial interval
below the first head. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (compose image Edge)
variable {C} {A F : M → M} {K L D : M}

theorem Products.commute (p : Products C L D m F)
    (h : ∀ x, J C a (J C D x) = J C D (J C L (J C L x)))
    (b : le i m) (x : M) :
    J C a (J C (F i) x) = J C (F i) (J C L (J C L x)) := by
  let Q := fun i => ∀ x, J C a (J C (F i) x) = J C (F i) (J C L (J C L x))
  have f := p.graph
  have df : Definable Q := by unfold Q; small_def
  refine reach df ?_ ?_ b x
  · intro u
    rw [p.start]
    exact h u
  intro n r ih u
  rw [p.step n r u,p.step n r (J C L (J C L u))]
  exact ih (J C L u)

theorem Products.jump (p : Products C L D m F) :
    ∃ a, lt a (P s) ∧ (∀ v, lt v (J C D (num 0)) → J C a v = v) ∧
      ∀ i, le (S (S i)) m → ∀ x, J C a (J C (F i) x) = J C (F (S (S i))) x := by
  obtain ⟨q,t⟩ := compose C.table L L
  let a := C.table.star D q
  have g : ∀ x, J C a (J C D x) = J C D (J C L (J C L x)) :=
    fun x => (C.table.act_intertwine ..).trans (congrArg (J C D) (t.action x))
  refine ⟨a,C.table.star_lt ..,
    C.table.fix_lift (q := q) (zero_le s) (fun u l => (not_lt_zero u l).elim) D,?_⟩
  intro i l x
  have v := lt_of_lt_of_le (lt_succ_self _) l
  have u := lt_trans (lt_succ_self _) v
  rw [p.commute g (le_of_lt u),p.step _ v,p.step _ u]

theorem Products.live (p : Products C L D m F) (g : Spine C r K A)
    (a : Advance C A r H (Scale.delta H) L) (u : le i m)
    (b : le (whereAt H m H) r) (l : lt (J C D (A r)) s) :
    lt (J C (F i) (A H)) s := by
  have d := le_trans (whereMono H u) b
  rw [p.slide g a u (le_refl _) d]
  exact earlier C l (g.mono d (le_of_lt (belowTip _)))

#print axioms Products.jump
#print axioms Products.live
end LTF.GROWTH.Small
