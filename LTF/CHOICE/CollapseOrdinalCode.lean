import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseInverse
import LTF.CHOICE.TapeRank
import LTF.CHOICE.LocalRelation

/-! A reflexive order on a subset of b codes the ordinal that
embeds into b with precisely that induced order. Diagonal entries
retain even the images of isolated points. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

def Relation (r : X → X → Prop) (f x y : X) :=
  ∃ i j, Reads r f i x ∧ Reads r f j y ∧ (i = j ∨ r i j)

def Represents (r : X → X → Prop) (f W : X) :=
  ∀ x y, Reads r W x y ↔ Relation r f x y

def Coded (r : X → X → Prop) (b W a : X) :=
  Ordinal r a ∧ ∃ f, Injects r f a b ∧ Represents r f W

theorem relationFormula (r : X → X → Prop) : Formula₃ r (Relation r) := by
  intro Γ instScope f x y hf hx hy
  unfold Relation
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.wk (.wk hf)) (.wk .top) (.wk (.wk hx)))
    (.both (TypedPure.reads (.wk (.wk hf)) .top (.wk (.wk hy)))
      (.either (.eq (.wk .top) .top) (.mem (.wk .top) .top)))

theorem codedFormula (r : X → X → Prop) (b : X) : Formula r (Coded r b) := by
  intro Γ instScope w a hw ha
  unfold Coded
  apply TypedPure.both (Base.ordinalPure ha)
  apply TypedPure.ex
  apply TypedPure.both (injectsPure .top (.wk ha) (.param b))
  unfold Represents
  apply TypedPure.all
  apply TypedPure.all
  exact .iff' (TypedPure.reads (.wk (.wk (.wk hw))) (.wk .top) .top)
    (relationFormula r (.wk (.wk .top)) (.wk .top) .top)

theorem encode (S : Sets r) (prod : Product r b b K)
    (ord : Ordinal r a) (inj : Injects r f a b) :
    ∃ W, Sub r W K ∧ Coded r b W a := by
  have dp : Formula r (Relation r f) := by
    intro Γ instScope x y hx hy
    exact relationFormula r (.param f) hx hy
  obtain ⟨W,pair,read⟩ := S.pack dp b b
  refine ⟨W,?_,ord,f,inj,?_⟩
  · intro p m
    obtain ⟨x,y,mx,o⟩ := pair p m
    have my := ((read x y).mp ⟨p,m,o⟩).2.1
    exact (prod p).mpr ⟨x,y,mx,my,o⟩
  intro x y
  apply (read x y).trans
  refine ⟨fun k => k.2.2,?_⟩
  rintro ⟨i,j,q,k,e⟩
  exact ⟨inj.1.2.2 i x q,inj.1.2.2 j y k,i,j,q,k,e⟩

#print axioms encode
end LTF.CHOICE.Collapse.Hartogs
