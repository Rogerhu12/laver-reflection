import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseBase

/-! Regularity is tested on graphs in the model.  For a definable
family of nonempty sets of bounds we can take their least elements
simultaneously without a choice principle. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {a d : X}

def RegularOn (r : X → X → Prop) (a d : X) :=
  ∀ f, MapsTo r f a d → ∃ b, r b d ∧ ∀ i x, Reads r f i x → r x b

structure Regular (r : X → X → Prop) (d : X) : Prop where
  limit : Limit r d
  bound : ∀ a, r a d → RegularOn r a d

def First (r P : X → X → Prop) (i x : X) :=
  P i x ∧ ∀ z, r z x → ¬ P i z

theorem firstFormula {P : X → X → Prop} (dp : Formula r P) :
    Formula r (First r P) := by
  intro Γ instScope i x hi hx
  unfold First
  apply TypedPure.both (dp hi hx)
  apply TypedPure.all
  exact .imp (.mem .top (.wk hx)) (.neg (dp (.wk hi) .top))

theorem RegularOn.uniform (reg : RegularOn r a d) (S : Sets r) (ord : Ordinal r d)
    {P : X → X → Prop} (dp : Formula r P)
    (inhabited : ∀ i, r i a → ∃ x, r x d ∧ P i x) :
    ∃ b, r b d ∧ ∀ i, r i a → ∃ x, r x b ∧ P i x := by
  have exist : ∀ i, r i a → ∃ x, r x d ∧ First r P i x := by
    intro i hi
    exact S.least (P := P i) (dp (.param i) .root) ord.1 (inhabited i hi)
  have one : ∀ i, r i a → ∀ x y, r x d → r y d → First r P i x → First r P i y →
      x = y := by
    intro i _ x y hx hy fx fy
    rcases ord.2.2 x y hx hy with e|l|l
    · exact e
    · exact (fy.2 x l fx.1).elim
    exact (fx.2 y l fy.1).elim
  obtain ⟨f,h,g⟩ := S.collect (firstFormula dp) exist one
  obtain ⟨b,hb,k⟩ := reg f h
  refine ⟨b,hb,?_⟩
  intro i hi
  obtain ⟨x,e,_⟩ := h.2.1 i hi
  exact ⟨x,k i x e,((g i x).mp e).2.2.1⟩

/-- Bound the union of the sections of a single internal relation. -/
def Bounds (r P : X → X → Prop) (i b : X) := ∀ x, P i x → r x b

theorem boundsFormula {P : X → X → Prop} (dp : Formula r P) :
    Formula r (Bounds r P) := by
  intro Γ instScope i b hi hb
  unfold Bounds
  apply TypedPure.all
  exact .imp (dp (.wk hi) .top) (.mem .top (.wk hb))

theorem RegularOn.sections (reg : RegularOn r a d) (S : Sets r) (ord : Ordinal r d)
    {P : X → X → Prop} (dp : Formula r P)
    (small : ∀ i, r i a → ∃ x, r x d ∧ Bounds r P i x) :
    ∃ b, r b d ∧ ∀ i, r i a → Bounds r P i b := by
  obtain ⟨b,hb,h⟩ := reg.uniform S ord (boundsFormula dp) small
  refine ⟨b,hb,?_⟩
  intro i hi x hit
  obtain ⟨y,hy,k⟩ := h i hi
  exact ord.2.1 b hb y hy x (k x hit)

#print axioms RegularOn.sections
end LTF.CHOICE.Collapse
