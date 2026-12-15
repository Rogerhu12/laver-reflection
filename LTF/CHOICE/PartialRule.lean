import LTF.CHOICE.Scope
import LTF.CHOICE.Recursion
import LTF.CHOICE.TapeOrdinals

/-! A partial ordinal recursion can be specified without assigning
mathematical meaning to inconsistent histories or to non-ordinals. -/
namespace LTF.CHOICE.Recursion
open G
variable {X : Type} {r : X → X → Prop} {F : X → X → X → Prop}
  {i x y z f g : X}

structure PartialRule (r : X → X → Prop) (F : X → X → X → Prop) : Prop where
  pure : Formula₃ r F
  localEq : ∀ {x f g y}, SameAt r x f g → F x f y → F x g y

def Exact (F : X → X → X → Prop) (x f y : X) :=
  F x f y ∧ ∀ z, F x f z → y = z

def Complete (F : X → X → X → Prop) (x f y : X) :=
  Exact F x f y ∨ ((¬ ∃ z, Exact F x f z) ∧ y = x)

theorem sameSymm (a : SameAt r x f g) : SameAt r x g f := fun i m y => (a i m y).symm

namespace PartialRule
variable (R : PartialRule r F)
include R

theorem exactFormula : Formula₃ r (Exact F) := by
  intro Γ instScope a b c ha hb hc
  unfold Exact
  apply TypedPure.both (R.pure ha hb hc)
  apply TypedPure.all
  exact .imp (R.pure (.wk ha) (.wk hb) .top) (.eq (.wk hc) .top)

theorem change (h : SameAt r x f g) (t : Exact F x f y) : Exact F x g y :=
  ⟨R.localEq h t.1,fun _ e => t.2 _ (R.localEq (sameSymm h) e)⟩

theorem extendRule : Rule r (Complete F) where
  pure := by
    intro Γ instScope a b c ha hb hc
    unfold Complete
    apply TypedPure.either (R.exactFormula ha hb hc)
    apply TypedPure.both _ (.eq hc ha)
    apply TypedPure.neg
    apply TypedPure.ex
    exact R.exactFormula (.wk ha) (.wk hb) .top
  localEq := by
    rintro x f g y h (a|⟨a,e⟩)
    · exact .inl (R.change h a)
    exact .inr ⟨fun ⟨z,t⟩ => a ⟨z,R.change (sameSymm h) t⟩,e⟩
  single := by
    rintro x f y z (a|⟨a,e⟩) (b|⟨b,t⟩)
    · exact a.2 z b.1
    · exact (b ⟨y,a⟩).elim
    · exact (a ⟨z,b⟩).elim
    exact e.trans t.symm
  total := by
    intro x f _
    by_cases a : ∃ y, Exact F x f y
    · obtain ⟨y,b⟩ := a
      exact ⟨y,.inl b⟩
    exact ⟨x,.inr ⟨a,rfl⟩⟩

end PartialRule

def Prefix (r : X → X → Prop) (F : X → X → X → Prop) (x f : X) :=
  TotalAt r f x ∧ ∀ i, r i x → ∀ y, Reads r f i y → Exact F i f y

theorem Prefix.single (R : PartialRule r F) (h : Prefix r F x f)
    (m : r i x) (a : Reads r f i y) (b : Reads r f i z) : y = z :=
  (h.2 i m _ a).2 _ (h.2 i m _ b).1

theorem Prefix.cut (h : Prefix r F x f) (o : Ordinal r x) (m : r i x) : Prefix r F i f :=
  ⟨fun j n => h.1 j (o.1 i m j n),fun j n => h.2 j (o.1 i m j n)⟩

#print axioms PartialRule.extendRule
end LTF.CHOICE.Recursion
