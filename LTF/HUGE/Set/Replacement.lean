import LTF.HUGE.Set.Relation
import LTF.CHOICE.TapeGround

/-! Use replacement at the represented binary predicate, retaining
the whole list of parameters under the shadowed output variable. -/
namespace LTF.HUGE.Standard
open G CHOICE
open B.Fm (Holds setAt)
open B.ZFHelpers
variable {X : Type} {r : X → X → Prop} {a b : Nat → X}
  {p : B.Fm} {F : X → X → Prop}

namespace Relations
theorem Represents.unique (h : Represents r F a p) (t : Parameters p a b)
    (g : ∃ y, F (b 0) y ∧ ∀ z, F (b 0) z → z = y) :
    Holds r b (uniqueOutput p) := by
  let j := span p + 4
  have h0 : 0 ≠ j := by unfold j; omega
  have hj : j ≠ 1 := by unfold j; omega
  obtain ⟨y,k,u⟩ := g
  change Holds r b (exF 1 (andF p (exF j (andF (.eq j 1)
    (.all 1 (.imp p (.eq 1 j)))))))
  rw [B.holds_exF]
  refine ⟨y,?_⟩
  rw [B.holds_andF,B.holds_exF]
  have fy := t.write (.inl (by decide : 1 < 2)) y
  refine ⟨(h _ fy).mpr ?_,y,?_⟩
  · simpa [setAt] using k
  rw [B.holds_andF]
  refine ⟨?_,?_⟩
  · simp [Holds,setAt,hj]
  intro z test
  have hz := (h _ ((fy.write (.inr (show span p ≤ j by unfold j; omega)) y).write
    (.inl (by decide : 1 < 2)) z)).mp test
  simp [setAt,h0] at hz
  simpa [Holds,setAt,hj] using u z hz

theorem Represents.image (h : Represents r F a p) (Z : ZFC r)
    (D : X) (f : FunctionalOn r F D) : Row r (ImageOf r F D) := by
  let i := span p + 2
  let j := i + 1
  have hi : span p ≤ i := by unfold i; omega
  have hj : span p ≤ j := by unfold j; omega
  have i₀ : i ≠ 0 := by unfold i; omega
  have i₁ : i ≠ 1 := by unfold i; omega
  have j₁ : j ≠ 1 := by unfold j i; omega
  have ij : i ≠ j := by unfold j; omega
  let s := setAt a i D
  have init : Parameters p a a := fun _ _ _ => rfl
  have d : Parameters p a s := init.write (.inr hi) D
  have good : Holds r s (.all 0 (.imp (.mem 0 i) (uniqueOutput p))) := by
    intro x hx
    have m : r x D := by simpa [Holds,s,setAt,i₀] using hx
    apply h.unique (d.write (.inl (by decide : 0 < 2)) x)
    simpa [setAt] using f x m
  have result : Holds r s (exF j (.all 1
      (iffF (.mem 1 j) (exF 0 (andF (.mem 0 i) p))))) := Z.replacementFor p a D good
  rw [B.holds_exF] at result
  obtain ⟨Y,k⟩ := result
  refine ⟨Y,fun y => ?_⟩
  let v := setAt (setAt s j Y) 1 y
  have t : Holds r v (iffF (.mem 1 j) (exF 0 (andF (.mem 0 i) p))) := k y
  have low : Parameters p a v := (d.write (.inr hj) Y).write (.inl (by decide : 1 < 2)) y
  have eq (x : X) : Holds r (setAt v 0 x) p ↔ F x y := by
    simpa [v,setAt] using h _ (low.write (.inl (by decide : 0 < 2)) x)
  simp only [B.holds_iffF,B.holds_exF,B.holds_andF,eq] at t
  simpa [v,s,Holds,setAt,i₀,i₁,j₁,ij,ImageOf] using t
end Relations

theorem ZFC.images (Z : ZFC r) : Henkin.Replacement r := by
  intro F d D
  obtain ⟨s,p,w⟩ := Relations.represent (r := r) D F (d (.wk .root) .top)
  exact w.image Z D

#print axioms ZFC.images
end LTF.HUGE.Standard
