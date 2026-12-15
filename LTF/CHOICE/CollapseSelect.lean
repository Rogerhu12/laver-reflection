import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseCofinality

/-! Internal choices indexed by a small ordinal. In particular this
constructs one graph of injections for a proposed cofinal family. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r R : X → X → Prop} {a d b f K : X}

def Request (r : X → X → Prop) (a K : X) (R : X → X → Prop) (t x : X) :=
  ∃ i, r i a ∧ MapsTo r t i K ∧ R i x

theorem DC.select (dc : DC r a) (S : Sets r) (ord : Ordinal r a) (dp : Formula r R)
    (total : ∀ i, r i a → ∃ x, r x K ∧ R i x) :
    ∃ f, MapsTo r f a K ∧ ∀ i x, Reads r f i x → R i x := by
  have dr : Formula r (Request r a K R) := by
    intro Γ instScope t x ht hx
    unfold Request
    apply TypedPure.ex
    exact .both (.mem .top (.param a)) (.both (mapsPure (.wk ht) .top (.param K))
      (dp .top (.wk hx)))
  have ok : Serial r a K (Request r a K R) := by
    intro i mi t m
    obtain ⟨x,mx,p⟩ := total i mi
    exact ⟨x,mx,i,mi,m,p⟩
  obtain ⟨g,m,run⟩ := dc.pureRule S ord dr ok
  refine ⟨g,m,?_⟩
  intro i x e
  obtain ⟨t,h,j,_,n,q⟩ := run i x e
  exact lengthEq S n (h.maps S.rows m ord.1 (inDomain m e)) ▸ q

def Labels (r : X → X → Prop) (a b f h : X) :=
  (∀ i, r i a → ∃ g, Reads r h i g) ∧
  (∀ i g g', Reads r h i g → Reads r h i g' → g = g') ∧
  ∀ i g, Reads r h i g → ∃ u, Reads r f i u ∧ Injects r g u b

theorem DC.labels (dc : DC r a) (S : Sets r) (ord : Ordinal r d)
    (ma : r a d) (mf : MapsTo r f a d) (lower : ∀ u, r u d → ∃ g, Injects r g u b) :
    ∃ h, Labels r a b f h := by
  obtain ⟨B,box⟩ := S.sequenceBox ord.1 b
  let R := fun i g => ∃ u, Reads r f i u ∧ Injects r g u b
  have dp : Formula r R := by
    intro Γ instScope i g hi hg
    unfold R
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) (.wk hi) .top)
      (injectsPure (.wk hg) .top (.param b))
  have total : ∀ i, r i a → ∃ g, r g B ∧ R i g := by
    intro i mi
    obtain ⟨u,e,_⟩ := mf.2.1 i mi
    have mu := mf.2.2 i u e
    obtain ⟨g,q⟩ := lower u mu
    exact ⟨g,box u mu g q.1,u,e,q⟩
  obtain ⟨h,m,q⟩ := dc.select S (ord.down ma) dp total
  refine ⟨h,?_,fun _ _ _ e l => single m e l,q⟩
  intro i mi
  obtain ⟨g,e,_⟩ := m.2.1 i mi
  exact ⟨g,e⟩

#print axioms DC.labels
end LTF.CHOICE.Collapse
