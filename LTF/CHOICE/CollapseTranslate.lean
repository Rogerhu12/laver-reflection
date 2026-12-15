import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseLiteral

/-! Translating a restriction graph on names. The set bounding
the cleaned inputs is collected in the smaller ground universe. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : Y → X} {d v L : X}

/-- Every old set lies in the value range permitted at one column. -/
def ColumnBounds (s : Y → Y → Prop) (r : X → X → Prop) (k : Y → X) (d v L : X) :=
  ∀ U, ∃ j, r j v ∧ ∀ y, s y U → ∀ i b, r i d → OP r i j b → Reads r L b (k y)

/-- The old embedding has an internal graph on every prescribed domain. -/
def Restricted (s : Y → Y → Prop) (r : X → X → Prop) (k m : Y → X) :=
  ∀ V, ∃ g, ∀ z, s z V → ∀ w, Reads r g (k z) w ↔ m z = w

theorem translated (S : Base s) (B : Base r) (I : Initial s r k)
    (small : ColumnBounds s r k d v L) (graph : Restricted s r k m) (A V : Y) :
    ∃ U j f, r j v ∧
      (∀ y, r y U → ∀ i b, r i d → OP r i j b → Reads r L b y) ∧
      (∀ z, s z V → r (Trim.clean B (k A) (k z)) U) ∧
      ∀ u w, Reads r f u w ↔
        ∃ z, s z V ∧ Trim.clean B (k A) (k z) = u ∧ m z = w := by
  obtain ⟨W,h⟩ := S.collect (fun x y => Trim.clean S A x = y) (Trim.cleanDef S A) V
  obtain ⟨j,mj,allow⟩ := small W
  have bound (z) (mz : s z V) : r (Trim.clean B (k A) (k z)) (k W) := by
    obtain ⟨a,ma,rfl⟩ := h z mz ⟨_,rfl⟩
    rw [← Trim.cleanUp I S B]
    exact (I.edge _ _).mp ma
  obtain ⟨g,e⟩ := graph V
  obtain ⟨t,mt,cl⟩ := B.rows.cover g
  let R := fun u w => ∃ a, r a (k V) ∧ Trim.clean B (k A) a = u ∧ Reads r g a w
  have dp : Formula r R := by
    intro Γ instScope u w hu hw
    unfold R
    apply TypedPure.ex
    exact .both (.mem .top (.param (k V)))
      (.both (Trim.cleanDef B (k A) .top (.wk hu)) (TypedPure.reads (.param g) .top (.wk hw)))
  obtain ⟨f,_,read⟩ := B.toSets.pack dp (k W) t
  refine ⟨k W,j,f,mj,?_,bound,?_⟩
  · intro y my
    obtain ⟨z,mz,rfl⟩ := (initialTrace I _ _).mp my
    exact allow z mz
  intro u w
  apply (read _ _).trans
  constructor
  · rintro ⟨_,_,a,ma,b,c⟩
    obtain ⟨z,mz,rfl⟩ := (initialTrace I _ _).mp ma
    exact ⟨z,mz,b,(e z mz _).mp c⟩
  rintro ⟨z,mz,rfl,rfl⟩
  have hit := (e z mz _).mpr rfl
  refine ⟨bound z mz,?_,k z,(I.edge _ _).mp mz,rfl,hit⟩
  obtain ⟨a,ma,u',w',_,q,o⟩ := hit
  exact cl _ (cl _ (cl _ mt _ ma) _ ((o w').mpr (.inr rfl))) _ ((q _).mpr (.inr rfl))

#print axioms translated
end LTF.CHOICE.Collapse
