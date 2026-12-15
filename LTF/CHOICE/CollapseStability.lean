import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseResident

/-! The witness stage at a limit is bounded inside the terminal
model. The parameterized formula for prefix membership is what
permits the use of regularity on a possibly nonstandard length. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {Y : Type} {s : Y → Y → Prop} {B : Base s} {δ : Y}
  {M : Y → Y → Prop}

structure Stages (B : Base s) (δ : Y) (M : Y → Y → Prop) : Prop where
  pure : Formula s M
  grow : ∀ a b, s a b → s b δ → ∀ z, s z (B.stage δ) → M a z → M b z
  later : ∀ a b, s a δ → s b δ → (∀ z, s z (B.stage a) → M b z) →
    ∃ c, s c δ ∧ Stable B (M c) a ∧ SizeBelow s (B.stage a) δ

theorem stableDef (B : Base s) (dp : Formula s M) :
    Formula s (fun a b => Stable B (M b) a) := by
  have eq (a b) : Stable B (M b) a ↔ ∃ A, B.stage a = A ∧ ∀ z, Sub s z A → M b z := by
    refine ⟨fun h => ⟨_,rfl,h⟩,?_⟩
    rintro ⟨_,rfl,h⟩
    exact h
  simp only [eq]
  intro Γ instScope a b ha hb
  apply TypedPure.ex
  apply TypedPure.both (B.stageDef (.wk ha) .top)
  apply TypedPure.all
  apply TypedPure.imp
  · unfold G.Sub
    apply TypedPure.all
    exact .imp (.mem .top (.wk .top)) (.mem .top (.wk (.wk .top)))
  exact dp (.wk (.wk hb)) .top

namespace Stages
variable (u : Stages B δ M) (reg : Regular s δ)
include u reg

theorem step {a : Y} (ma : s a δ)
    (previous : ∀ j, s j a → ∃ b, s b δ ∧ Stable B (M b) j) :
    ∃ c, s c δ ∧ Stable B (M c) a ∧ SizeBelow s (B.stage a) δ := by
  obtain ⟨b,mb,h⟩ := (reg.bound a ma).uniform (P := fun j b => Stable B (M b) j) B.toSets reg.limit.1
    (stableDef B u.pure) previous
  apply u.later a b ma mb
  intro x mx
  obtain ⟨j,mj,q⟩ := (B.stageFormula a x).mp mx
  obtain ⟨v,mv,k⟩ := h j mj
  exact u.grow v b mv mb x (B.stageMono reg.limit.1 ma _ mx) (k x q)

theorem stable (a : Y) (ma : s a δ) : ∃ b, s b δ ∧ Stable B (M b) a := by
  let Q := fun j => ¬ ∃ b, s b δ ∧ Stable B (M b) j
  have dp : TypedPure s id Q := by
    unfold Q
    apply TypedPure.neg
    apply TypedPure.ex
    exact .both (.mem .top (.param δ)) (stableDef B u.pure (.wk .root) .top)
  apply Classical.byContradiction
  intro no
  obtain ⟨j,mj,bad,first⟩ := B.toSets.least dp reg.limit.1.1 ⟨a,ma,no⟩
  obtain ⟨b,mb,h,_⟩ := u.step reg mj (fun k e => Classical.byContradiction (first k e))
  exact bad ⟨b,mb,h⟩

theorem small (a : Y) (ma : s a δ) : SizeBelow s (B.stage a) δ := by
  obtain ⟨_,_,_,e⟩ := u.step reg ma (fun j l => u.stable reg j (reg.limit.1.1 a ma j l))
  exact e

theorem exhaustive {z : Y} (m : s z (B.stage δ)) : ∃ b, s b δ ∧ M b z := by
  obtain ⟨j,l,q⟩ := (B.stageFormula δ z).mp m
  obtain ⟨b,mb,k⟩ := u.stable reg j l
  exact ⟨b,mb,k z q⟩

end Stages
#print axioms Stages.stable
end LTF.CHOICE.Collapse
