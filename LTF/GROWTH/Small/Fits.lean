import LTF.GROWTH.Small.Grid

/-! Delete the top of each prefix column. The same shortened prefix
works for any deadline later than the top of its last full column. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (Front Saved Edge image)
variable {C} {A : M → M} {K B : M}

theorem Spine.fits (g : Spine C r K A) (b : le (add H (Scale.delta H)) r)
    (p : lt (num 1) s) (u : Saved s H B A)
    (h : Trail (Follows C A H) k (num 0) w) (l : lt (J C w (A r)) s)
    (a : le j H) (late : lt (J C w (A H)) t) :
    LTF.GROWTH.Trial.FitsAt s c j B t k := by
  obtain ⟨F,f,z,_,bound,steps⟩ := g.passage b h l
  have v := le_trans a (firstBound b)
  have small (i : M) (e : le i k) : lt (J C (F i) (A H)) s :=
    lt_of_le_of_lt (bound i e) (earlier C l
      (g.mono (firstBound b) (le_of_lt (belowTip _))))
  have below (i : M) (_e : le i k) : le (J C (F i) (A j)) (J C (F i) (A H)) :=
    C.table.act_mono ((g.source (firstBound b)).mono a (le_refl _))
  have atJ (i : M) (e : le i k) : lt (J C (F i) (A j)) s :=
    lt_of_le_of_lt (below i e) (small i e)
  obtain ⟨W,get⟩ := g.grid v p f atJ
  obtain ⟨x,dx,q⟩ := get _ (zero_le _)
  refine ⟨W,x,dx,?_,?_,?_⟩
  · intro i r
    have e : J C (F (num 0)) (A i) = A i := by
      rw [z]
      exact C.table.atZero (le_of_lt (g.bound (le_trans r v)))
    exact ⟨_,u i (le_trans r a),e ▸ (show Digit s x i (J C (F (num 0)) (A i)) from q i r)⟩
  · intro i e
    obtain ⟨y,dy,save⟩ := get _ e
    exact ⟨y,_,dy,columnOf ((g.source v).map (atJ i e)) save,save _ (le_refl _),
      lt_of_le_of_lt (le_trans (below i e) (bound i e)) late⟩
  intro i e
  obtain ⟨y,dy,sy⟩ := get _ (le_of_lt e)
  obtain ⟨z,dz,sz⟩ := get _ (succ_le_of_lt e)
  exact ⟨y,z,dy,dz,segmentOf (edgeShort (steps _ e) a) sy sz⟩

#print axioms Spine.fits
end LTF.GROWTH.Small
