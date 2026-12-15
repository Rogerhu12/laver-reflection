import LTF.CHOICE.Scope
import LTF.CHOICE.CollapsePrefix

/-! The witnesses are indexed by any cofinal set of ground sites.
The formula at an ordinal says that a name worked at some earlier
site. Missing coordinates, including an initial gap, are allowed. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
  {i : X → Y} {B : Base s} {δ T : X} {M : Y → Y → Prop}

def EarlierAt (s : Y → Y → Prop) (U : Y) (M : Y → Y → Prop) (b z : Y) :=
  ∃ a, s a U ∧ s a b ∧ M a z

theorem earlierAtFormula (U : Y) (dp : Formula s M) : Formula s (EarlierAt s U M) := by
  intro Γ instScope b z hb hz
  unfold EarlierAt
  apply TypedPure.ex
  exact .both (.mem .top (.param U)) (.both (.mem .top (.wk hb)) (dp .top (.wk hz)))

structure StageTower (r : X → X → Prop) (i : X → Y) (B : Base s)
    (δ T : X) (M : Y → Y → Prop) where
  initial : Initial r s i
  lim : Limit s (i δ)
  pure : Formula s M
  model : ∀ a : {x // r x T}, r a.val δ → StageModel s (i δ)
  resident : ∀ (a : {x // r x T}) ma, Resident B (i δ) (M (i a.val)) (model a ma).inc
  grow : ∀ (a : {x // r x T}) ma (b : {x // r x T}) mb, r a.val b.val → (model a ma).Within (model b mb)
  cofinal : ∀ a, r a δ → ∃ b : {x // r x T}, r b.val δ ∧ r a b.val
  broad : ∀ a, r a δ → ∃ b : {x // r x T}, ∃ mb : r b.val δ, ∃ d,
    (model b mb).r d (model b mb).top ∧ Recovers (model b mb).r s (model b mb).inc d ∧
    s (i a) ((model b mb).inc d)
  collapse : ∀ b mb V, s ((model b mb).inc V) (B.stage (i δ)) →
    ∃ c : {x // r x T}, ∃ mc : r c.val δ, (model c mc).Captures ((model b mb).inc V)

namespace StageTower
variable (Twr : StageTower r i B δ T M)
include Twr

theorem regular : Regular s (i δ) := by
  refine ⟨Twr.lim,?_⟩
  intro x mx
  obtain ⟨a,m,rfl⟩ := (initialTrace Twr.initial _ _).mp mx
  obtain ⟨b,mb,_,l,e,q⟩ := Twr.broad a m
  exact (Twr.model b mb).bounded l e q

theorem earlier {b z : Y} (mb : s b (i δ)) (mz : s z (B.stage (i δ)))
    (h : EarlierAt s (i T) M b z) :
    ∃ a : {x // r x T}, ∃ ma : r a.val δ, s (i a.val) b ∧ ∃ x, (Twr.model a ma).inc x = z := by
  obtain ⟨w,m,l,e⟩ := h
  obtain ⟨x,mx,rfl⟩ := (initialTrace Twr.initial _ _).mp m
  have ma := (Twr.initial.edge _ _).mpr (Twr.lim.1.1 b mb _ l)
  exact ⟨⟨x,mx⟩,ma,l,(Twr.resident ⟨x,mx⟩ ma z mz).mp e⟩

end StageTower
#print axioms StageTower.regular
end LTF.CHOICE.Collapse
