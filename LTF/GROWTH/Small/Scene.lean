import LTF.GROWTH.Small.Clock

/-! A synchronized family, including the four auxiliary columns
which precede the displayed trial. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (image Edge)

structure Scene (A : M → M) (H l D a : M) (F : M → M) : Prop where
  graph : Definable₂ (fun i u => F i = u)
  start : F (num 0) = D
  live : ∀ i, le i (day l) → lt (J C (F i) (A H)) s
  edge : ∀ i j, lt i j → le j (day l) →
    Edge C.table (num 0) H (image C.table (F i) A) (image C.table (F j) A)
  base : ∀ i, lt (num 0) i → le i (day l) →
    Edge C.table (num 0) H A (image C.table (F i) A)
  small : lt a (P s)
  fix : ∀ v, lt v (J C D (num 0)) → J C a v = v
  shift : ∀ i, le (S (S i)) (day l) → ∀ x, J C a (J C (F i) x) = J C (F (S (S i))) x

variable {C} {A F : M → M} {K L D : M}

theorem Spine.scene (g : Spine C r K A) (b : le (reserve H l) r)
    (hp : lt (num 0) H) (p : lt (num 1) s)
    (h : Trail (Follows C A H) k (num 0) D) (low : lt (J C D (A r)) s) :
    ∃ a F, Scene C A H l D a F := by
  have t := le_trans (reserveEnough ..) b
  obtain ⟨L,_,adv,dest⟩ := g.fixed t
  obtain ⟨U,u⟩ := products C L D (day l)
  have bound := fun i (hi : le i (day l)) => u.live g adv hi b low
  have next := fun i (hi : lt i (day l)) =>
    (u.next dest hi).next (g.edge t) (bound _ (succ_le_of_lt hi))
  have all : ∀ i j, lt i j → le j (day l) →
      Edge C.table (num 0) H (image C.table (U i) A) (image C.table (U j) A) :=
    fun _ _ a z => g.along (firstBound t) hp p u.graph bound next a z
  obtain ⟨a,w,f,q⟩ := u.jump
  refine ⟨a,U,u.graph,u.start,bound,all,?_,w,f,q⟩
  intro i z l
  have e := all _ _ z l
  rw [u.start] at e
  exact g.fromBase t hp p h low e

theorem Scene.late (e : Scene C A H l D a F) :
    lt (J C D (A H)) (J C (F (num 4)) (A (num 0))) := by
  have q := e.edge _ _ (num_lt.mpr (by decide : 0 < 4)) (dayHigh _)
  rw [e.start] at q
  exact q.sep

#print axioms Spine.scene
#print axioms Scene.late
end LTF.GROWTH.Small
