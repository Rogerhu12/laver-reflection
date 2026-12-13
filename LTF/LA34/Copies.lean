import LTF.LA34.Padding
import LTF.LA34.Agreement

/-! Tag the valuation part of a diagram cell by its source assignment.
The tag is stored only in the length of a trailing run of defaults.
Consequently visits with conflicting signs can coexist even if the
formula being generalized is not known to be well formed. -/
namespace LTF.LA34
open LTF.A.Model
variable {M : Type} [Ops M]

def offset (L B e u : M) := add e (mul (cap L B) u)

def Copy (L B e u v : M) := ∃ w, Box L B w ∧ Pad (offset L B e u) w v

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option maxHeartbeats 12000000 in
theorem copyDef (L B e : M) : Definable₂ (Copy L B e) := by
  have hb := box_def L B
  unfold Definable₂ Copy offset Pad padCap cap Value Gets Drops DropClosed mark bit pair S
  definable

variable [IsPA M]

private theorem lengthEq {N N' u u' v : M} (h : Pad N u v) (g : Pad N' u' v) :
    add N u = add N' u' := by
  have bound {r s a b : M} (p : Pad r a v) (q : Pad s b v) :
      le (S (add s b)) (S (add r a)) := by
    apply le_of_not_lt
    intro lt'
    obtain ⟨x,⟨y,_,d⟩,_⟩ := q.2.2 _ lt'
    have pos := pair_pos x y
    rw [drops_unique d p.2.1] at pos
    exact lt_irrefl _ pos
  exact succ_inj (le_antisymm (bound g h) (bound h g))

theorem Copy.fresh {L B e u v : M} (h : Copy L B e u v) : e ≠ v := by
  obtain ⟨w,_,pad⟩ := h
  have hi := lt_of_le_of_lt (le_add_right e (mul (cap L B) u)) pad.large
  intro eq
  rw [eq] at hi
  exact lt_irrefl _ hi

theorem Copy.unique {L B e u t v : M} (h : Copy L B e u v) (g : Copy L B e t v) : u = t := by
  obtain ⟨w,hw,pw⟩ := h
  obtain ⟨z,hz,pz⟩ := g
  have eq := lengthEq pw pz
  unfold offset at eq
  rw [add_assoc,add_assoc] at eq
  have same := add_left_cancel eq
  rcases lt_trichotomy u t with lt'|rfl|gt'
  · have bad := Comprehension.separate (w := z) lt' hw.1
    rw [same] at bad
    exact (lt_irrefl _ bad).elim
  · rfl
  · have bad := Comprehension.separate (w := w) gt' hz.1
    rw [same] at bad
    exact (lt_irrefl _ bad).elim

private def limit (L B e h : M) := padCap (offset L B e h) (cap L B)

private theorem under {L B e u v h : M} (copy : Copy L B e u v) (small : lt u h) :
    lt v (limit L B e h) := by
  obtain ⟨w,hw,pad⟩ := copy
  apply lt_of_lt_of_le (pad.bound hw.1)
  unfold limit padCap cap
  apply pow_le_pow_two
  apply mul_le_mul_left
  apply le_of_lt
  apply succ_lt_succ
  apply add_lt_add_right
  apply add_lt_add_left
  exact mul_lt_mul_of_pos_left small (two_pow_pos _)

theorem Copy.advance {L B e u v : M} (copy : Copy L B e u v)
    (one : lt (num 1) B) {i x : M} (hi : lt i L) (hx : lt x B) (t : M) :
    ∃ z, Update v i x z ∧ Copy L B e t z := by
  obtain ⟨w,hw,pad⟩ := copy
  obtain ⟨a,upd,ha⟩ := box_update hw one hi hx
  obtain ⟨z,pz⟩ := pad_exists (offset L B e t) a
  exact ⟨z,⟨(pz.value i x).mpr upd.1,fun j ne y h => (pz.value j y).mpr
    (upd.2 j ne y ((pad.value j y).mp h))⟩,a,ha,pz⟩

theorem copyFromRoot {L B e : M} (box : Box L B e)
    (one : lt (num 1) B) {i x : M} (hi : lt i L) (hx : lt x B) (t : M) :
    ∃ z, Update e i x z ∧ Copy L B e t z := by
  obtain ⟨a,upd,ha⟩ := box_update box one hi hx
  obtain ⟨z,pz⟩ := pad_exists (offset L B e t) a
  exact ⟨z,⟨(pz.value i x).mpr upd.1,fun j ne y h => (pz.value j y).mpr
    (upd.2 j ne y h)⟩,a,ha,pz⟩

theorem markSmall {h c u : M} (m : mark h c u) : lt c h ∧ lt u h := by
  obtain ⟨q,_,r,_,eq⟩ := m
  rw [eq]
  have t := lt_of_lt_of_le (fst_lt_pair (pair c u) q) (le_add_right _ r)
  exact ⟨lt_trans (fst_lt_pair _ _) t,lt_trans (snd_lt_pair _ _) t⟩

def Cloned (L B e r h g : M) : Prop :=
  ∀ c v, mark g c v ↔ (c = r ∧ v = e) ∨ ∃ u, mark h c u ∧ Copy L B e u v

theorem clone (L B e r h : M) : ∃ g, Cloned L B e r h g := by
  let P := fun j => ∃ c v, pair c v = j ∧
    ((c = r ∧ v = e) ∨ ∃ u, mark h c u ∧ Copy L B e u v)
  have dp : Definable P := by
    have d := copyDef L B e
    unfold P mark bit pair S
    definable
  obtain ⟨g,put,get⟩ := _root_.LTF.B.HeadCheck.table dp
    (pair (pair r h) (pair e (limit L B e h)))
  refine ⟨g,?_⟩
  intro c v
  constructor
  · intro m
    obtain ⟨x,y,eq,a⟩ := get (pair c v) m
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact a
  · intro a
    refine put _ ?_ ⟨c,v,rfl,a⟩
    rcases a with ⟨rfl,rfl⟩|⟨u,m,t⟩
    · exact pair_lt_pair (fst_lt_pair _ _) (fst_lt_pair _ _)
    · obtain ⟨hc,hu⟩ := markSmall m
      exact pair_lt_pair (lt_trans hc (snd_lt_pair _ _))
        (lt_trans (under t hu) (snd_lt_pair _ _))

theorem Cloned.atCopy {L B e r h g u v : M} (f : Cloned L B e r h g)
    (t : Copy L B e u v) (c : M) : mark g c v ↔ mark h c u := by
  rw [f c v]
  constructor
  · rintro (⟨_,eq⟩|⟨u',m,t'⟩)
    · exact (t.fresh eq.symm).elim
    · rw [t.unique t']
      exact m
  · exact fun m => .inr ⟨u,m,t⟩

end LTF.LA34
