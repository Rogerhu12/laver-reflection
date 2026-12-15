import LTF.GROWTH.Small.Move

/-! The canonical short edge. The row chosen for the witness at i
only has to work on the prefix through i. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (Front Edge Witness image)

variable {C} {A : M → M} {K h : M}

theorem Spine.source (g : Spine C r K A) (h : le H r) : Front s (num 0) H A :=
  ⟨g.bound h,fun p q => g.inc p (le_trans q (le_trans h (le_of_lt (belowTip _)))),
    zero_le _⟩

theorem Spine.dest (g : Spine C r K A) (b : le (add H (Scale.delta H)) r) :
    Front s (num 0) H (target A H) :=
  ⟨g.bound (indexBound (le_refl H) b),
    fun p q => g.inc (indexLt H p) (le_trans (indexBound q b) (le_of_lt (belowTip _))),
    zero_le _⟩

theorem Spine.edge (g : Spine C r K A) (b : le (add H (Scale.delta H)) r) :
    Edge C.table (num 0) H A (target A H) := by
  refine ⟨g.source (firstBound b),g.dest b,?_,fun i h => ?_⟩
  · have l : lt H (index H (num 0)) := by rw [indexZero]; exact lt_succ_self _
    exact g.inc l (le_trans (indexBound (zero_le _) b) (le_of_lt (belowTip _)))
  obtain ⟨a,p,_,t,u⟩ := g.phase b (le_of_lt h) (g.dummy _)
  refine ⟨a,⟨⟨p,?_⟩,u,.inr (Phase.guard t h b)⟩⟩
  intro x e
  rw [g.zero] at e
  exact (not_lt_zero x e).elim

theorem edgeCongr {B U V : M → M} (e : Edge C.table h H A B)
    (u : ∀ i, le i H → A i = U i) (v : ∀ i, le i H → B i = V i) :
    Edge C.table h H U V := by
  have adapt {X Y : M → M} (f : Front s h H X) (d : ∀ i, le i H → X i = Y i) :
      Front s h H Y := by
    refine ⟨by rw [← d _ (le_refl _)]; exact f.top,?_,by rw [← d _ (zero_le _)]; exact f.start⟩
    intro i k p q
    rw [← d _ q,← d _ (le_trans (le_of_lt p) q)]
    exact f.inc p q
  refine ⟨adapt e.src u,adapt e.dst v,?_,fun i l => ?_⟩
  · rw [← u _ (le_refl _),← v _ (zero_le _)]
    exact e.sep
  obtain ⟨a,f⟩ := e.atPos i l
  refine ⟨a,⟨by rw [← u _ (zero_le _)]; exact f.row,?_,?_⟩⟩
  · intro j p
    have b := le_trans p (le_of_lt l)
    rw [← u _ b,← v _ b]
    exact f.agree j p
  rw [← v _ (le_of_lt l),← v _ (succ_le_of_lt l)]
  exact f.guard

theorem edgeShort {B : M → M} (e : Edge C.table h H A B)
    (p : le j H) : Edge C.table h j A B :=
  ⟨e.src.cut p,e.dst.cut p,e.before p (zero_le _),fun i l => e.atPos i (lt_of_lt_of_le l p)⟩

#print axioms Spine.edge
#print axioms edgeCongr
end LTF.GROWTH.Small
