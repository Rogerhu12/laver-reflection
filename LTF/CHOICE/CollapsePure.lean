import LTF.CHOICE.CollapseUnion

/-! Purity of the condition test, including the quantifier over
internal injections into the key set. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Γ : Type} {r : X → X → Prop} {u v w : Γ → X}

theorem mapsPure (hu : Var id u) (hv : Var id v) (hw : Var id w) :
    Pure r id (fun z => MapsTo r (u z) (v z) (w z)) := by
  unfold MapsTo
  apply Pure.both
  · apply Pure.all
    apply Pure.imp (.mem .top (.wk hu))
    apply Pure.ex
    apply Pure.ex
    exact .both (.mem (.wk .top) (.wk (.wk (.wk hv))))
      (Pure.op (.wk .top) .top (.wk (.wk .top)))
  apply Pure.both
  · apply Pure.all
    apply Pure.imp (.mem .top (.wk hv))
    apply Pure.ex
    apply Pure.both (Pure.reads (.wk (.wk hu)) (.wk .top) .top)
    apply Pure.all
    exact .imp (Pure.reads (.wk (.wk (.wk hu))) (.wk (.wk .top)) .top)
      (.eq .top (.wk .top))
  apply Pure.all
  apply Pure.all
  exact .imp (Pure.reads (.wk (.wk hu)) (.wk .top) .top) (.mem .top (.wk (.wk hw)))

theorem injectsPure (hu : Var id u) (hv : Var id v) (hw : Var id w) :
    Pure r id (fun z => Injects r (u z) (v z) (w z)) := by
  unfold Injects
  apply Pure.both (mapsPure hu hv hw)
  apply Pure.all
  apply Pure.all
  apply Pure.all
  exact .imp (Pure.reads (.wk (.wk (.wk hu))) (.wk (.wk .top)) .top)
    (.imp (Pure.reads (.wk (.wk (.wk hu))) (.wk .top) .top) (.eq (.wk (.wk .top)) (.wk .top)))

theorem locatedPure (hu : Var id u) (hv : Var id v) :
    Pure r id (fun z => Located r (u z) (v z)) := by
  unfold Located
  apply Pure.ex
  exact Pure.reads (.wk hu) (.wk hv) .top

theorem smallPure (d K : X) (hu : Var id u) :
    Pure r id (fun z => Small r d K (u z)) := by
  unfold Small
  apply Pure.all
  apply Pure.imp (injectsPure .top (.param d) (.param K))
  apply Pure.ex
  apply Pure.both (.mem .top (.param d))
  apply Pure.all
  apply Pure.all
  exact .imp (Pure.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    (.imp (locatedPure (.wk (.wk (.wk (.wk hu)))) .top) (.mem (.wk .top) (.wk (.wk .top))))

private theorem conditionIff (r : X → X → Prop) (d K L t : X) :
    Condition r d K L t ↔
      (∀ p, r p t → ∃ x y, r x K ∧ Reads r L x y ∧ OP r x y p) ∧
      Compatible r t t ∧ Small r d K t :=
  ⟨fun h => ⟨h.typed,h.one,h.small⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem conditionPure (r : X → X → Prop) (d K L : X) : Pure r id (Condition r d K L) := by
  change Pure r id (fun t => Condition r d K L t)
  simp only [conditionIff]
  apply Pure.both
  · apply Pure.all
    apply Pure.imp (.mem .top (.wk .root))
    apply Pure.ex
    apply Pure.ex
    exact .both (.mem (.wk .top) (.param K)) (.both (Pure.reads (.param L) (.wk .top) .top)
      (Pure.op (.wk .top) .top (.wk (.wk .top))))
  apply Pure.both
  · unfold Compatible
    apply Pure.all
    apply Pure.all
    apply Pure.all
    exact .imp (Pure.reads (.wk (.wk (.wk .root))) (.wk (.wk .top)) (.wk .top))
      (.imp (Pure.reads (.wk (.wk (.wk .root))) (.wk (.wk .top)) .top) (.eq (.wk .top) .top))
  exact smallPure d K .root

#print axioms conditionPure
end LTF.CHOICE.Collapse
