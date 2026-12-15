import LTF.HUGE.Set.Graph

/-! A choice function for any internal family of nonempty sets, read
from the one additional axiom of the common proof predicate. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
def ChoiceProperty (r : X → X → Prop) :=
  ∀ A, (∀ a, r a A → ¬ G.EmptyAt r a) →
    ∃ f, GraphOn r f A ∧ ∀ a, r a A → ∃ y, r y a ∧ G.Reads r f a y

theorem choice : View r i s Transfer.choiceZ (ChoiceProperty r) := by
  unfold Transfer.choiceZ ChoiceProperty onSet inSet
  apply View.all
  intro A
  apply View.imp
  · apply View.all
    intro a
    exact .imp (.mem .top Slot.top.wk) (.neg (.empty .top))
  apply View.ex
  intro f
  apply View.both
  · exact .graph .top Slot.top.wk
  apply View.all
  intro a
  apply View.imp
  · exact .mem .top Slot.top.wk.wk
  apply View.ex
  intro t
  exact .both (.mem .top Slot.top.wk) (.entry Slot.top.wk.wk Slot.top.wk .top)
end LTF.HUGE.Standard.Template

namespace LTF.HUGE.Standard.ZFC
open Template G
open LaverReflection (N)
open EXPORT.SchemeCode.Reify (syntaxKit)
variable {X : Type} {r : X → X → Prop}

theorem chooseOn (Z : ZFC r) (A : X) (h : ∀ a, r a A → ∃ x, r x a) :
    ∃ f, FunctionalOn r (Reads r f) A ∧ ∀ a, r a A → ∀ x, Reads r f a x → r x a := by
  have ax : ChoiceProperty r :=
    (Template.choice (i := N 0) (s := fun _ => A) (r := r)).atForm
      (syntaxKit.axiomChoice (N 0)).property |>.mp (Z.choiceFunction (fun _ => A))
  obtain ⟨f,g,u⟩ := ax A fun a m e => by
    obtain ⟨x,k⟩ := h a m
    exact e x k
  refine ⟨f,g.2,?_⟩
  intro a m x t
  obtain ⟨v,_,un⟩ := g.2 a m
  obtain ⟨y,e,k⟩ := u a m
  rw [(un x t).trans (un y k).symm]
  exact e

#print axioms chooseOn
end LTF.HUGE.Standard.ZFC
