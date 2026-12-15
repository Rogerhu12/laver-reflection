import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseChoice

/-! Internal composition and comparison of histories. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K B f g h t i x : X}

def Composition (r : X → X → Prop) (f g i y : X) :=
  ∃ x, Reads r f i x ∧ Reads r g x y

theorem compositionFormula (r : X → X → Prop) (f g : X) :
    Formula r (Composition r f g) := by
  intro Γ instScope i y hi hy
  unfold Composition
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param f) (.wk hi) .top) (TypedPure.reads (.param g) .top (.wk hy))

theorem Sets.compose (S : Sets r) (m : MapsTo r f d K) (n : MapsTo r g K B) :
    ∃ h, MapsTo r h d B ∧
      ∀ i x y, Reads r f i x → Reads r g x y → Reads r h i y := by
  have total : ∀ i, r i d → ∃ y, r y B ∧ Composition r f g i y := by
    intro i mi
    obtain ⟨x,e,_⟩ := m.2.1 i mi
    obtain ⟨y,q,_⟩ := n.2.1 x (m.2.2 i x e)
    exact ⟨y,n.2.2 x y q,x,e,q⟩
  have uniq : ∀ i, r i d → ∀ y z, r y B → r z B →
      Composition r f g i y → Composition r f g i z → y = z := by
    rintro _ _ _ _ _ _ ⟨x,a,b⟩ ⟨u,c,e⟩
    rw [single m c a] at e
    exact single n b e
  obtain ⟨h,q,read⟩ := S.collect (compositionFormula r f g) total uniq
  exact ⟨h,q,fun i x y e k => (read i y).mpr ⟨inDomain m e,n.2.2 x y k,x,e,k⟩⟩

theorem Sets.isHistory (S : Sets r) (m : MapsTo r t i K) (n : MapsTo r f d K)
    (agrees : ∀ j y, Reads r t j y → Reads r f j y) : History r f i t := by
  apply (S.fullHistory m).change
  intro j mj y
  refine ⟨agrees j y,?_⟩
  intro hit
  obtain ⟨z,e,_⟩ := m.2.1 j mj
  exact single n (agrees j z e) hit ▸ e

theorem Sets.mapExt (S : Sets r) (m : MapsTo r f d K) (n : MapsTo r g d K)
    (agrees : ∀ j y, Reads r f j y → Reads r g j y) : f = g :=
  S.ext f g (fun p => (S.isHistory m n agrees p).trans (S.fullHistory n p).symm)

#print axioms Sets.compose
end LTF.CHOICE.Collapse
