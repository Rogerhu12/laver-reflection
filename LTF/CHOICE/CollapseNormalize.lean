import LTF.CHOICE.CollapseClean

/-! Normalization commutes with initial embeddings. The graph of
the normalization operation is pure in the original ground. -/
namespace LTF.CHOICE.Collapse.Trim
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {A f x y : X}

theorem Good.up (h : Good r A f) (I : Initial r s i) : Good s (i A) (i f) := by
  intro u v e
  obtain ⟨a,b,rfl,rfl,q⟩ := oldEntry I e
  constructor
  · intro z w l m
    obtain ⟨c,p,rfl,rfl,k⟩ := oldEntry I l
    obtain ⟨j,d,t⟩ := (h _ _ q).1 c p k ((I.edge _ _).mpr m)
    exact ⟨_,I.read_up d,I.read_up t⟩
  intro z mz
  obtain ⟨j,rfl⟩ := I.down b z mz
  obtain ⟨c,p,v,l,m,k,o⟩ := (h _ _ q).2 j ((I.edge _ _).mpr mz)
  exact ⟨_,_,_,I.read_up l,(I.edge _ _).mp m,I.read_up k,I.pair_up o⟩

theorem Result.up (h : Result r A x y) (I : Initial r s i) :
    Result s (i A) (i x) (i y) := by
  obtain ⟨f,g,e⟩ := h
  exact ⟨i f,g.up I,I.read_up e⟩

noncomputable def clean (B : Base r) (A x : X) :=
  Classical.choose (existsResult B A x)

theorem spec (B : Base r) (A x : X) : Result r A x (clean B A x) :=
  Classical.choose_spec (existsResult B A x)

theorem cleanDef (B : Base r) (A : X) : Formula r (fun x y => clean B A x = y) := by
  have h (x y : X) : clean B A x = y ↔ Result r A x y :=
    ⟨fun e => e ▸ spec B A x,fun m => (spec B A x).unique B m⟩
  intro Γ instScope x y hx hy
  simp only [h]
  exact resultFormula r A hx hy

theorem cleanUp (I : Initial r s i) (B : Base r) (D : Base s) (A x : X) :
    i (clean B A x) = clean D (i A) (i x) :=
  ((spec B A x).up I).unique D (spec _ _ _)

theorem cleanRead (B : Base r) (A x y p : X) :
    Reads r (clean B A x) y p ↔ r p A ∧ ∃ a, Reads r x a p ∧ clean B A a = y := by
  obtain ⟨f,h,e⟩ := spec B A x
  constructor
  · rintro ⟨z,m,o⟩
    obtain ⟨a,q,b,l,k,d,pair⟩ := (h _ _ e).2 z m
    obtain ⟨rfl,rfl⟩ := op_unique o pair
    exact ⟨k,a,l,(spec B A a).unique B ⟨f,h,d⟩⟩
  rintro ⟨m,a,q,rfl⟩
  obtain ⟨b,d,l⟩ := (h _ _ e).1 a p q m
  rwa [(spec B A a).unique B ⟨f,h,d⟩]

#print axioms cleanUp
end LTF.CHOICE.Collapse.Trim
