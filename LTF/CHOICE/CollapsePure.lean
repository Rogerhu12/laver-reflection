import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseUnion

/-! Purity of the condition test, including the quantifier over
internal injections into the key set. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Γ : Type} [Scope X Γ] {r : X → X → Prop} {u v w : Γ → X}

theorem mapsPure (hu : SlotVar id u) (hv : SlotVar id v) (hw : SlotVar id w) :
    TypedPure r id (fun z => MapsTo r (u z) (v z) (w z)) := by
  unfold MapsTo
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (.wk hu))
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.wk (.wk (.wk hv))))
      (TypedPure.op (.wk .top) .top (.wk (.wk .top)))
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (.wk hv))
    apply TypedPure.ex
    apply TypedPure.both (TypedPure.reads (.wk (.wk hu)) (.wk .top) .top)
    apply TypedPure.all
    exact .imp (TypedPure.reads (.wk (.wk (.wk hu))) (.wk (.wk .top)) .top)
      (.eq .top (.wk .top))
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk hu)) (.wk .top) .top) (.mem .top (.wk (.wk hw)))

theorem injectsPure (hu : SlotVar id u) (hv : SlotVar id v) (hw : SlotVar id w) :
    TypedPure r id (fun z => Injects r (u z) (v z) (w z)) := by
  unfold Injects
  apply TypedPure.both (mapsPure hu hv hw)
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk (.wk hu))) (.wk (.wk .top)) .top)
    (.imp (TypedPure.reads (.wk (.wk (.wk hu))) (.wk .top) .top) (.eq (.wk (.wk .top)) (.wk .top)))

theorem locatedPure (hu : SlotVar id u) (hv : SlotVar id v) :
    TypedPure r id (fun z => Located r (u z) (v z)) := by
  unfold Located
  apply TypedPure.ex
  exact TypedPure.reads (.wk hu) (.wk hv) .top

theorem smallPure (d K : X) (hu : SlotVar id u) :
    TypedPure r id (fun z => Small r d K (u z)) := by
  unfold Small
  apply TypedPure.all
  apply TypedPure.imp (injectsPure .top (.param d) (.param K))
  apply TypedPure.ex
  apply TypedPure.both (.mem .top (.param d))
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    (.imp (locatedPure (.wk (.wk (.wk (.wk hu)))) .top) (.mem (.wk .top) (.wk (.wk .top))))

private theorem conditionIff (r : X → X → Prop) (d K L t : X) :
    Condition r d K L t ↔
      (∀ p, r p t → ∃ x y, r x K ∧ Reads r L x y ∧ OP r x y p) ∧
      Compatible r t t ∧ Small r d K t :=
  ⟨fun h => ⟨h.typed,h.one,h.small⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem conditionPure (r : X → X → Prop) (d K L : X) : TypedPure r id (Condition r d K L) := by
  change TypedPure r id (fun t => Condition r d K L t)
  simp only [conditionIff]
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (.wk .root))
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param K)) (.both (TypedPure.reads (.param L) (.wk .top) .top)
      (TypedPure.op (.wk .top) .top (.wk (.wk .top))))
  apply TypedPure.both
  · unfold Compatible
    apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (TypedPure.reads (.wk (.wk (.wk .root))) (.wk (.wk .top)) (.wk .top))
      (.imp (TypedPure.reads (.wk (.wk (.wk .root))) (.wk (.wk .top)) .top) (.eq (.wk .top) .top))
  exact smallPure d K .root

#print axioms conditionPure
end LTF.CHOICE.Collapse
