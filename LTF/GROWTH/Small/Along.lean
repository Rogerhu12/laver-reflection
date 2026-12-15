import LTF.GROWTH.Small.Fits

/-! For nonadjacent columns use the project's transitivity proof on
their actual digit codes. This also covers nonstandard path lengths. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (Edge image Chain track block read_eq)
variable {C} {A B F : M → M} {K : M}

theorem Spine.along (g : Spine C r K A) (hr : le H r) (hp : lt (num 0) H)
    (p : lt (num 1) s) (f : Definable₂ (fun i u => F i = u))
    (low : ∀ i, le i n → lt (J C (F i) (A H)) s)
    (step : ∀ i, lt i n → Edge C.table (num 0) H (image C.table (F i) A)
      (image C.table (F (S i)) A)) (u : lt i j) (v : le j n) :
    Edge C.table (num 0) H (image C.table (F i) A) (image C.table (F j) A) := by
  obtain ⟨X,get⟩ := g.grid hr p f low
  have hit (m : M) (l : le m n) (a : M) (z : le a H) :
      track s H X m a = image C.table (F m) A a := by
    obtain ⟨_,e,t⟩ := get m l
    unfold track block
    rw [read_eq e,read_eq (t a z)]
  have chain : Chain C.table (num 0) H n X := by
    refine ⟨hp,fun m l => ?_,fun m l => ?_⟩
    · obtain ⟨y,e,t⟩ := get m l
      exact ⟨y,e,columnOf ((g.source hr).map (low m l)) t,zero_le _⟩
    exact edgeCongr (step m l) (fun a h => (hit m (le_of_lt l) a h).symm)
      (fun a h => (hit _ (succ_le_of_lt l) a h).symm)
  exact edgeCongr (chain.along u v) (hit _ (le_trans (le_of_lt u) v)) (hit _ v)

theorem Spine.fromBase (g : Spine C r K A) (b : le (add H (Scale.delta H)) r)
    (hp : lt (num 0) H) (p : lt (num 1) s)
    (h : Trail (Follows C A H) k (num 0) w) (l : lt (J C w (A r)) s)
    (edge : Edge C.table (num 0) H (image C.table w A) B) :
    Edge C.table (num 0) H A B := by
  have id (i : M) (e : le i H) : image C.table (num 0) A i = A i :=
    C.table.atZero (le_of_lt (g.bound (le_trans e (firstBound b))))
  rcases zero_le k with z|z
  · obtain ⟨F,f,a,d,low,t⟩ := g.passage b h l
    have s := g.along (firstBound b) hp p f
      (fun _ r => lt_of_le_of_lt (low _ r) edge.src.top) t z (le_refl k)
    rw [a,d] at s
    exact edgeCongr (s.trans edge) id (fun _ _ => rfl)
  rw [← z] at h
  rw [← h.empty] at edge
  exact edgeCongr edge id (fun _ _ => rfl)

#print axioms Spine.along
#print axioms Spine.fromBase
end LTF.GROWTH.Small
