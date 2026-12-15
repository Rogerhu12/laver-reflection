import LTF.CHOICE.CollapseValue

/-! Evaluation is absolute along initial embeddings.  In particular
a transitive image containing a filter contains the values of all
of its own names at that filter. -/
namespace LTF.CHOICE.Collapse.Valuation
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {inc : X → Y}
  {F f x y : X}

theorem Good.up (h : Good r F f) (I : Initial r s inc) : Good s (inc F) (inc f) := by
  intro u v e
  obtain ⟨a,b,rfl,rfl,q⟩ := oldEntry I e
  constructor
  · intro z w l m
    obtain ⟨i,p,rfl,rfl,k⟩ := oldEntry I l
    obtain ⟨j,d,t⟩ := (h _ _ q).1 i p k ((I.edge _ _).mpr m)
    exact ⟨inc j,I.read_up d,(I.edge _ _).mp t⟩
  intro z mz
  obtain ⟨j,rfl⟩ := I.down b z mz
  obtain ⟨i,p,l,m,k⟩ := (h _ _ q).2 j ((I.edge _ _).mpr mz)
  exact ⟨inc i,inc p,I.read_up l,(I.edge _ _).mp m,I.read_up k⟩

theorem Value.up (h : Value r F x y) (I : Initial r s inc) :
    Value s (inc F) (inc x) (inc y) := by
  obtain ⟨f,g,e⟩ := h
  exact ⟨inc f,g.up I,I.read_up e⟩

noncomputable def val (B : Base r) (F x : X) :=
  Classical.choose (existsValue B F x)

theorem valSpec (B : Base r) (F x : X) : Value r F x (val B F x) :=
  Classical.choose_spec (existsValue B F x)

theorem valDef (B : Base r) (F : X) : Formula r (fun x y => val B F x = y) := by
  have h (x y : X) : val B F x = y ↔ Value r F x y :=
    ⟨fun e => e ▸ valSpec B F x,fun q => (valSpec B F x).unique B q⟩
  intro Γ instScope x y hx hy
  simp only [h]
  exact valueFormula r F hx hy

theorem valUp (I : Initial r s inc) (B : Base r) (D : Base s) (F x : X) :
    inc (val B F x) = val D (inc F) (inc x) :=
  ((valSpec B F x).up I).unique D (valSpec _ _ _)

theorem valEntry (B : Base r) (F x y : X) :
    r y (val B F x) ↔ ∃ a p, Reads r x a p ∧ r p F ∧ val B F a = y := by
  obtain ⟨f,h,e⟩ := valSpec B F x
  constructor
  · intro m
    obtain ⟨a,p,q,l,k⟩ := (h _ _ e).2 y m
    exact ⟨a,p,q,l,(valSpec B F a).unique B ⟨f,h,k⟩⟩
  rintro ⟨a,p,q,l,rfl⟩
  obtain ⟨v,k,m⟩ := (h _ _ e).1 a p q l
  rwa [(valSpec B F a).unique B ⟨f,h,k⟩]

#print axioms valUp
end LTF.CHOICE.Collapse.Valuation
