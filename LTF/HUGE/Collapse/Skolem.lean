import LTF.HUGE.Collapse.Simultaneous

/-! Finitely many Skolem tests will be imposed on the same coordinate.
These tests have parameters from the entire model. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {L V : X} (S : Seed r I U k t) (C : Catalogue r t L)
include S C

theorem witnessIn (P : X → Prop) :
    Large r U (fun x => (∃ y, r y (C.Z.B.stage t) ∧ P y) → ∃ y, Hull r L x y ∧ P y) := by
  by_cases h : ∃ y, r y (C.Z.B.stage t) ∧ P y
  · obtain ⟨y,m,n⟩ := h
    exact (inside S C m).mono (fun _ l _ => ⟨y,l,n⟩)
  exact S.F.every (fun _ _ e => False.elim (h e))

theorem skolem₂ {R : X → X → X → Prop} (p : D3 r R) :
    Large r U (fun x => ∀ i, Hull r L x i → ∀ j, Hull r L x j →
      (∃ y, r y (C.Z.B.stage t) ∧ R i j y) → ∃ y, Hull r L x y ∧ R i j y) := by
  let P := fun i j x => (∃ y, r y (C.Z.B.stage t) ∧ R i j y) → ∃ y, Hull r L x y ∧ R i j y
  have d : D3 r P := by
    intro Γ sc i j x u v w
    unfold P
    apply TypedPure.imp
    · apply TypedPure.ex
      exact .both (.mem .top (par (C.Z.B.stage t))) (p (.wk u) (.wk v) .top)
    apply TypedPure.ex
    exact .both (hullDef (.wk w) .top) (p (.wk u) (.wk v) .top)
  exact simultaneous₂ S C d (fun i _ j _ => witnessIn S C (R i j))

theorem skolem₃ {R : X → X → X → X → Prop} (p : D4 r R) :
    Large r U (fun x => ∀ a, Hull r L x a → ∀ i, Hull r L x i → ∀ j, Hull r L x j →
      (∃ y, r y (C.Z.B.stage t) ∧ R a i j y) → ∃ y, Hull r L x y ∧ R a i j y) := by
  let P := fun a i j x => (∃ y, r y (C.Z.B.stage t) ∧ R a i j y) → ∃ y, Hull r L x y ∧ R a i j y
  have d : D4 r P := by
    intro Γ sc a i j x m u v w
    unfold P
    apply TypedPure.imp
    · apply TypedPure.ex
      exact .both (.mem .top (par (C.Z.B.stage t))) (p (.wk m) (.wk u) (.wk v) .top)
    apply TypedPure.ex
    exact .both (hullDef (.wk w) .top) (p (.wk m) (.wk u) (.wk v) .top)
  exact simultaneous₃ S C d (fun a _ i _ j _ => witnessIn S C (R a i j))

theorem distinct :
    Large r U (fun x => ∀ y, Hull r L x y → ∀ z, Hull r L x z →
      (∀ i, Hull r L x i → (r i y ↔ r i z)) → y = z) := by
  let R := fun y z i => ¬ (r i y ↔ r i z)
  have p : D3 r R := fun a b c => .neg (.iff' (.mem c a) (.mem c b))
  apply (skolem₂ S C p).cut S.F
  intro x m test y hy z hz h
  apply S.Z.ext
  intro i
  apply Classical.byContradiction
  intro n
  have it : r i (C.Z.B.stage t) := by
    apply Classical.byContradiction
    intro no
    have cl := C.Z.B.stageClosed C.lim.1
    exact n ⟨fun e => False.elim (no (cl y (C.sub (S.sub m) hy) i e)),
      fun e => False.elim (no (cl z (C.sub (S.sub m) hz) i e))⟩
  obtain ⟨j,w,v⟩ := test y hy z hz ⟨i,it,n⟩
  exact v (h j w)

theorem includeSmall (p : Enumerated r k V) (sub : Sub r V (C.Z.B.stage t)) :
    Large r U (fun x => ∀ z, r z V → Hull r L x z) := by
  obtain ⟨a,f,l,m,o⟩ := p
  let P := fun i x => ∀ z, Reads r f i z → Hull r L x z
  have d : D2 r P := by
    intro Γ sc i x u v
    unfold P
    apply TypedPure.all
    exact .imp (.reads (par f) (.wk u) .top) (hullDef (.wk v) .top)
  have all : ∀ i, r i a → Large r U (P i) := by
    intro i h
    obtain ⟨z,e,j⟩ := read m h
    exact (inside S C (sub z j)).mono (fun _ w _ g => unique m e g ▸ w)
  apply (S.small l d all).mono
  intro x h z w
  obtain ⟨i,b,e⟩ := o z w
  exact h i b z e

#print axioms skolem₃
#print axioms distinct
end LTF.HUGE.Standard.Collapse
