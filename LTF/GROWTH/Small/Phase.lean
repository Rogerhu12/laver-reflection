import LTF.GROWTH.Small.Cost

/-! A common target on the prefix and a prescribed translation on
its tail. Different products may be chosen for different endpoints. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (compose)

def Phase (A : M → M) (r H j x y : M) :=
  ∃ a, lt a (P s) ∧ le (J C a x) y ∧ Advance C A r j (bill H j) a ∧
    ∀ i, le i j → J C a (A i) = target A H i

variable {C} {A : M → M} {K : M}

theorem Spine.phaseZero (g : Spine C r K A) (b : le (add H (Scale.delta H)) r)
    (p : Trail (Link C A r) (mul (bill H (num 0)) (S H)) x y) :
    Phase C A r H (num 0) x y := by
  obtain ⟨a,v,_,t,e⟩ := g.glide (zero_le _) (zero_le _) p
  refine ⟨a,v,e,t,fun i l => ?_⟩
  rw [le_antisymm l (zero_le _)]
  exact t _ (zero_le _) (indexBound (zero_le _) b)

theorem Phase.guard (p : Advance C A r j (bill H j) a)
    (hj : lt j H) (b : le (add H (Scale.delta H)) r) :
    J C a (target A H j) = target A H (S j) := by
  unfold target
  rw [indexStep]
  exact p _ (intoIndex ..) (indexBudget hj b)

theorem extendPhase (hj : lt j H) (b : le (add H (Scale.delta H)) r)
    (p : Phase C A r H j y z)
    (q : Glide C A r (S j) (mul H (P j)) x y) :
    Phase C A r H (S j) x z := by
  obtain ⟨a,_,l,old,t⟩ := p
  obtain ⟨d,_,fix,shift,m⟩ := q
  obtain ⟨w,e⟩ := compose C.table a d
  have h : Advance C A r (S j) (bill H j) a :=
    fun i v => old i (le_trans (le_of_lt (lt_succ_self j)) v)
  refine ⟨w,e.small,le_trans (.inr (e.action _)) (le_trans (C.table.act_mono m) l),
    ?_,fun i u => ?_⟩
  · rw [billStep]
    exact shift.combine h e
  rcases u with v|rfl
  · exact (e.action _).trans ((congrArg (J C a) (fix _ v)).trans (t _ (lt_succ.mp v)))
  have atNext : J C d (A (S j)) = target A H j := by
    unfold target
    rw [← indexStart]
    exact shift _ (le_refl _) (by rw [indexStart]; exact indexBound (le_of_lt hj) b)
  exact (e.action _).trans ((congrArg (J C a) atNext).trans (Phase.guard old hj b))

#print axioms extendPhase
end LTF.GROWTH.Small
