import LTF.TOPQUOT.ImageEnv
import LTF.TOPQUOT.FilterMove

/-! Define the image track by quantifying over names. In particular
no index of the track is decoded as an external natural number. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
namespace Well

theorem goodDef (w : World M X) :
    Definable (fun u => G.W w.mem (w.read u)) := by
  let t := good (m := 1) 0
  have h (u : M) : G.W w.mem (w.read u) ↔
      w.holds (num t.code.body.code) (pair u (num 0)) := by
    rw [w.standard,t.eval]
    change G.W w.mem (w.read u) ↔ G.W w.mem (w.value (pair u (num 0)) (num 0))
    rw [w.ofLookup (Assignment.first _ _)]
  simp only [h]
  exact app₂ w.defined (dt_const _) (dt_pair (dt_var 0) (dt_const _))

namespace Data
variable {w : World M X} (L : Data w)

theorem keepDef (s : Slicing w) :
    Definable₂ (fun a y => keep s (w.read a) = L.world.read y) := by
  have spec (a y : M) : keep s (w.read a) = L.world.read y ↔
      ∀ t, (G.W w.mem (w.read y) ∧ w.mem (w.read t) (w.read y)) ↔
        w.mem (w.read t) (w.read a) ∧ G.W w.mem (w.read t) := by
    change keep s (w.read a) = L.proj (w.read y) ↔ _
    constructor
    · intro eq t
      rw [← L.row,← eq]
      exact keeps s _ _
    intro h
    apply Subtype.ext
    symm
    apply L.uniqueKeep
    intro z
    have k := h (w.quote z)
    rw [w.read_quote] at k
    exact (L.row _ _).trans k
  simp only [spec]
  unfold Definable₂
  apply dp_all
  apply dp_iff
  · apply dp_and
    · apply app₁ (goodDef w) <;> apply dt_var
    apply app₂ w.memDef <;> apply dt_var
  apply dp_and
  · apply app₂ w.memDef <;> apply dt_var
  apply app₁ (goodDef w) <;> apply dt_var

def track (s : Slicing w) (A : M → M → Prop) (i : M) (y : Part w.mem) :=
  ∃ a, A i a ∧ keep s (w.read a) = y

theorem trackDef (s : Slicing w) {A : M → M → Prop} (d : Definable₂ A) :
    Definable₂ (fun i y => track s A i (L.world.read y)) := by
  unfold Definable₂ track
  apply dp_ex
  apply dp_and
  · apply app₂ d <;> apply dt_var
  apply app₂ (L.keepDef s) <;> apply dt_var

theorem trackStep (s : Slicing w) {h : X → X} (elem : Elementary w w h)
    (map : ∀ a, h (w.read a) = w.read (imageName a)) {A : M → M → Prop} {i : M}
    (step : ∀ a, A i a → A (S i) (imageName a)) {y : Part w.mem} (hy : track s A i y) :
    track s A (S i) (L.view.induced h y) := by
  obtain ⟨a,ha,rfl⟩ := hy
  exact ⟨_,step a ha,by rw [L.commutes s elem,map]⟩

theorem trackBound (s : Slicing w) {b : X} (full : FullSub w.mem b)
    {A : M → M → Prop} {i : M} (low : ∀ a, A i a → w.mem (w.read a) b)
    {y : Part w.mem} (hy : track s A i y) :
    L.world.mem y (keep s b) := by
  obtain ⟨a,ha,rfl⟩ := hy
  exact L.lower s full (low a ha)

#print axioms trackDef
#print axioms trackStep
end Data
end Well
end LTF.TOPQUOT
