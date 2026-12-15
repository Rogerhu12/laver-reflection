import LTF.HUGE.Set.Ordinals

/-! Read cardinality, order types of traces and all internal indices. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

theorem surjection (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (onto a b c) (G.MapsTo r x y z ∧ ∀ t, r t z → ∃ l, r l y ∧ G.Reads r x l t) := by
  unfold onto onSet inSet
  apply View.both
  · exact .mapsTo ha hb hc
  apply View.all
  intro vY
  apply View.imp
  · exact .mem .top hc.wk
  apply View.ex
  intro vX
  exact .both (.mem .top hb.wk.wk) (.entry ha.wk.wk .top Slot.top.wk)

theorem injection (ha : Slot i s a x) (hb : Slot i s b y) :
    View r i s (injOn a b) (∀ u, r u y → ∀ v, r v y → ∀ t, G.Reads r x u t ∧ G.Reads r x v t → u = v) := by
  unfold injOn onSet
  apply View.all
  intro vX
  apply View.imp
  · exact .mem .top hb.wk
  apply View.all
  intro vY
  apply View.imp
  · exact .mem .top hb.wk.wk
  apply View.all
  intro vZt
  exact .imp (.both (.entry ha.wk.wk.wk Slot.top.wk.wk .top) (.entry ha.wk.wk.wk Slot.top.wk .top)) (.eq Slot.top.wk.wk Slot.top.wk)

theorem bijection (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (bijects a b c) (Bijection r x y z) := by
  unfold bijects Bijection
  exact .both (.surjection ha hb hc) (.injection ha hb)

theorem card (ha : Slot i s a x) (hb : Slot i s b y) :
    View r i s (cardinalAbove a b) (CardinalAbove r x y) := by
  unfold cardinalAbove onSet CardinalAbove
  apply View.both
  · exact .ord hb
  apply View.both
  · exact .mem ha hb
  apply View.all
  intro vB
  apply View.imp
  · exact .mem .top hb.wk
  apply View.neg
  apply View.ex
  intro vF
  exact .bijection .top Slot.top.wk hb.wk.wk

theorem traceType (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (orderType a b c) (TraceType r x y z) := by
  unfold orderType ex₂ onSet all₂ TraceType
  apply View.ex
  intro vTt
  apply View.ex
  intro vF
  apply View.both
  · apply View.all
    intro vZt
    exact .iff (.mem .top Slot.top.wk.wk) (.both (.mem .top ha.wk.wk.wk) (.mem .top hb.wk.wk.wk))
  apply View.both
  · exact .bijection .top hc.wk.wk Slot.top.wk
  apply View.all
  intro vI
  apply View.imp
  · exact .mem .top hc.wk.wk.wk
  apply View.all
  intro vJ
  apply View.imp
  · exact .mem .top hc.wk.wk.wk.wk
  apply View.all
  intro vU
  apply View.all
  intro vV
  exact .imp (.both (.entry Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk) (.entry Slot.top.wk.wk.wk.wk Slot.top.wk.wk .top)) (.iff (.mem Slot.top.wk.wk.wk Slot.top.wk.wk) (.mem Slot.top.wk .top))

theorem orbits (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) (hd : Slot i s d u) (he : Slot i s e v) :
    View r i s (indices a b c d e) (Indices r x y z u v) := by
  unfold indices ex₂ onSet Indices
  apply View.ex
  intro vD
  apply View.ex
  intro vO
  apply View.both
  · exact .next ha.wk.wk Slot.top.wk
  apply View.both
  · exact .empty .top
  apply View.both
  · exact .graph hc.wk.wk Slot.top.wk
  apply View.both
  · exact .entry hc.wk.wk .top hd.wk.wk
  apply View.both
  · exact .entry hc.wk.wk ha.wk.wk he.wk.wk
  apply View.both
  · apply View.all
    intro vI
    apply View.imp
    · exact .mem .top Slot.top.wk.wk
    apply View.ex
    intro vX
    exact .both (.entry hc.wk.wk.wk.wk Slot.top.wk .top) (.card hb.wk.wk.wk.wk .top)
  apply View.all
  intro vI
  apply View.imp
  · exact .mem .top Slot.top.wk.wk
  apply View.all
  intro vJ
  apply View.imp
  · exact .mem .top Slot.top.wk.wk.wk
  apply View.imp
  · exact .mem Slot.top.wk .top
  apply View.ex
  intro vX
  apply View.ex
  intro vY
  exact .both (.entry hc.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk) (.both (.entry hc.wk.wk.wk.wk.wk.wk Slot.top.wk.wk .top) (.mem Slot.top.wk .top))

#print axioms orbits
#print axioms traceType
end View
end LTF.HUGE.Standard.Template
