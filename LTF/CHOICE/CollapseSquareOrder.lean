import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseHeightOrder

/-! Minimize the height inside the set of realized heights, then
apply lexicographic minimization at that height. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

theorem minimum (S : Sets r) (p : Product r b b K) (lim : Limit r b)
    (u : X) (sub : Sub r u K) (ne : ∃ x, r x u) :
    ∃ x, r x u ∧ ∀ y, r y u → ¬ OrderAt r b y x := by
  obtain ⟨z,mz⟩ := ne
  obtain ⟨c,mc,e⟩ := insideSome lim p (sub z mz)
  have dp : TypedPure r id (fun a => ∃ w, r w u ∧ Inside r a w) := by
    apply TypedPure.ex
    exact .both (.mem .top (.param u)) (insideFormula r (.wk .root) .top)
  obtain ⟨a,ma,⟨w,mw,g⟩,first⟩ := S.least dp lim.1.1 ⟨c,mc,z,mz,e⟩
  obtain ⟨v,h⟩ := S.sep (Inside r a) (insideFormula r (.param a) .root) u
  obtain ⟨x,mx,low⟩ := p.minimum S lim.1 lim.1 v
    (fun y m => sub _ ((h y).mp m).1) ⟨w,(h w).mpr ⟨mw,g⟩⟩
  obtain ⟨t,k⟩ := (h x).mp mx
  refine ⟨x,t,?_⟩
  rintro y my (⟨j,mj,l,n⟩|⟨n,l⟩)
  · rcases lim.1.2.2 j a mj ma with eq|q|q
    · exact n (eq.symm ▸ k)
    · exact first j q ⟨y,my,l⟩
    exact n (k.mono q (lim.1.2.1 j mj))
  have t : Inside r a y := Classical.byContradiction (fun q => n ⟨a,ma,k,q⟩)
  exact low _ ((h y).mpr ⟨my,t⟩) l

theorem ordered (S : Sets r) (p : Product r b b K) (lim : Limit r b) :
    ∃ W, WellOrdered r K W ∧ ∀ x y, r x K → r y K → Before r b x y → Reads r W x y := by
  obtain ⟨W,_,read⟩ := S.pack (orderFormula r b) K K
  refine ⟨W,⟨?_,?_⟩,fun x y mx my v => (read x y).mpr ⟨mx,my,.inl v⟩⟩
  · intro x y mx my
    rcases orderCompare S p lim.1 mx my with e|e|e
    · exact .inl e
    · exact .inr (.inl ((read x y).mpr ⟨mx,my,e⟩))
    exact .inr (.inr ((read y x).mpr ⟨my,mx,e⟩))
  intro u sub ne
  obtain ⟨x,mx,h⟩ := minimum S p lim u sub ne
  exact ⟨x,mx,fun y my l => h y my ((read y x).mp l).2.2⟩

#print axioms ordered
end LTF.CHOICE.Collapse.Hartogs
