import LTF.CHOICE.CollapseTerminal

/-! A prefix extension below a fixed inaccessible. The local ordinals
and maps are transported by its initial embedding. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {Y : Type} {s : Y → Y → Prop} {δ a : Y} {B : Base s}
  {R : Y → Prop}

structure StageModel (s : Y → Y → Prop) (δ : Y) where
  X : Type
  r : X → X → Prop
  A : Base r
  inc : X → Y
  initial : Initial r s inc
  top : X
  eq : inc top = δ
  reg : Regular r top

namespace StageModel
variable (p : StageModel s δ)

def Within (q : StageModel s δ) := ∀ x, ∃ y, q.inc y = p.inc x

def Captures (U : Y) := ∃ d, p.r d p.top ∧ Recovers p.r s p.inc d ∧
  ∃ V b f, p.inc V = U ∧ p.r b d ∧ Injects p.r f V b

theorem index (m : s a δ) : ∃ b, p.r b p.top ∧ p.inc b = a := by
  rw [← p.eq] at m
  exact (initialTrace p.initial _ _).mp m

theorem oldStage (h : Resident B δ R p.inc) (m : s a δ)
    (members : ∀ z, s z (B.stage a) → R z) :
    ∃ V, p.inc V = B.stage a := by
  obtain ⟨b,mb,rfl⟩ := p.index m
  exact ⟨_,h.stage p.initial p.A (p.reg.limit.1.down mb) m members⟩

theorem stable (h : Resident B δ R p.inc) (m : s a δ) (ord : Ordinal s δ)
    (hit : p.Captures (B.stage a)) : Stable B R a ∧ SizeBelow s (B.stage a) δ := by
  obtain ⟨d,md,short,V,b,f,e,l,k⟩ := hit
  have low : s (p.inc d) δ := Eq.mp (congrArg (s (p.inc d)) p.eq) ((p.initial.edge _ _).mp md)
  exact h.subsets p.initial p.A short m e l low ord k

theorem bounded {d : p.X} (md : p.r d p.top)
    (short : Recovers p.r s p.inc d) (m : s a (p.inc d)) : RegularOn s a δ := by
  obtain ⟨b,mb,rfl⟩ := (initialTrace p.initial _ _).mp m
  exact Eq.mp (congrArg (RegularOn s (p.inc b)) p.eq)
    (terminalRegular p.initial short mb (p.reg.limit.1.1 d md b mb) p.reg)

end StageModel
#print axioms StageModel.stable
end LTF.CHOICE.Collapse
