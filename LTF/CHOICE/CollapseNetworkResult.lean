import LTF.CHOICE.CollapseNetwork
import LTF.CHOICE.CollapseSegmentChoice

namespace LTF.CHOICE.Collapse.StageTower
open LTF.G
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
  {i : X → Y} {B : Base s} {δ T : X} {M : Y → Y → Prop}
  (Twr : StageTower r i B δ T M)
include Twr

theorem later {a b : Y} (ma : s a (i δ)) (mb : s b (i δ))
    (old : ∀ z, s z (B.stage a) → EarlierAt s (i T) M b z) :
    ∃ c, s c (i δ) ∧ Stable B (EarlierAt s (i T) M c) a ∧
      SizeBelow s (B.stage a) (i δ) := by
  obtain ⟨u,mu,rfl⟩ := (initialTrace Twr.initial _ _).mp mb
  obtain ⟨v,mv,l⟩ := Twr.cofinal u mu
  have all : ∀ z, s z (B.stage a) → M (i v.val) z := by
    intro z mz
    have low := B.stageMono Twr.lim.1 ma _ mz
    obtain ⟨w,mw,k,x,rfl⟩ := Twr.earlier mb low (old _ mz)
    have lt := (Twr.initial.edge _ _).mpr ((Twr.lim.1.down
      ((Twr.initial.edge _ _).mp mv)).1 _ ((Twr.initial.edge _ _).mp l) _ k)
    exact (Twr.resident v mv _ low).mpr (Twr.grow w mw v mv lt x)
  obtain ⟨V,e⟩ := (Twr.model v mv).oldStage (Twr.resident v mv) ma all
  have low : s ((Twr.model v mv).inc V) (B.stage (i δ)) := by
    rw [e]
    exact subStage B ma (fun _ m => m)
  obtain ⟨c,mc,k⟩ := Twr.collapse v mv V low
  rw [e] at k
  obtain ⟨stable,sz⟩ := (Twr.model c mc).stable (Twr.resident c mc) ma Twr.lim.1 k
  obtain ⟨d,md,h⟩ := Twr.lim.2.2 _ ((Twr.initial.edge _ _).mp mc)
  exact ⟨d,md,fun z sub => ⟨_,(Twr.initial.edge _ _).mp c.property,h,stable z sub⟩,sz⟩

theorem stages : Stages B (i δ) (EarlierAt s (i T) M) := by
  refine ⟨earlierAtFormula _ Twr.pure,?_,fun _ _ ma mb => Twr.later ma mb⟩
  rintro a b l mb z _ ⟨c,m,e,h⟩
  exact ⟨c,m,Twr.lim.1.2.1 b mb a l c e,h⟩

theorem terminal {j : Z → Y} (A : Base t) (I : Initial t s j)
    {d : Z} (ord : Ordinal t d) (eq : j d = i δ)
    (endpoints : ∀ b mb x, ∃ y, j y = (Twr.model b mb).inc x) :
    j (A.stage d) = B.stage (i δ) := by
  apply Twr.stages.terminal Twr.regular A I ord eq
  intro b mb z mz h
  obtain ⟨a,ma,_,x,rfl⟩ := Twr.earlier mb mz h
  exact endpoints a ma x

#print axioms stages
#print axioms terminal
end LTF.CHOICE.Collapse.StageTower
