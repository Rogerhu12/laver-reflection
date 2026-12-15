import LTF.HUGE.Set.Graph

/-! Semantics of the relative intersections, including the empty index set. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

theorem ultrafilter (ha : Slot i s a x) (hb : Slot i s b y) :
    View r i s (ultra a b) (Ultra r x y) := by
  unfold ultra onSet inSet Ultra
  apply View.both
  · exact .mem ha hb
  apply View.both
  · apply View.all
    intro vX
    exact .imp (.mem .top hb.wk) (.both (.sub .top ha.wk) (.neg (.empty .top)))
  apply View.both
  · apply View.all
    intro vX
    apply View.imp
    · exact .mem .top hb.wk
    apply View.all
    intro vY
    exact .imp (.both (.sub Slot.top.wk .top) (.sub .top ha.wk.wk)) (.mem .top hb.wk.wk)
  apply View.both
  · apply View.all
    intro vX
    apply View.imp
    · exact .mem .top hb.wk
    apply View.all
    intro vY
    apply View.imp
    · exact .mem .top hb.wk.wk
    apply View.ex
    intro vD
    apply View.both
    · exact .mem .top hb.wk.wk.wk
    apply View.all
    intro vR
    exact .iff (.mem .top Slot.top.wk) (.both (.mem .top Slot.top.wk.wk.wk) (.mem .top Slot.top.wk.wk))
  apply View.all
  intro vX
  apply View.imp
  · exact .sub .top ha.wk
  apply View.ex
  intro vY
  apply View.both
  · apply View.all
    intro vR
    exact .iff (.mem .top Slot.top.wk) (.both (.mem .top ha.wk.wk.wk) (.neg (.mem .top Slot.top.wk.wk)))
  exact .iff (.mem Slot.top.wk hb.wk.wk) (.neg (.mem .top hb.wk.wk))

theorem intersections (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (completeAt a b c) (CompleteAt r x y z) := by
  unfold completeAt onSet inSet CompleteAt
  apply View.all
  intro vB
  apply View.imp
  · exact .mem .top hc.wk
  apply View.all
  intro vF
  apply View.imp
  · exact .mapsTo .top Slot.top.wk hb.wk.wk
  apply View.ex
  intro vX
  apply View.both
  · exact .mem .top hb.wk.wk.wk
  apply View.all
  intro vR
  apply View.iff
  · exact .mem .top Slot.top.wk
  apply View.both
  · exact .mem .top ha.wk.wk.wk.wk
  apply View.all
  intro vJ
  apply View.imp
  · exact .mem .top Slot.top.wk.wk.wk.wk
  apply View.ex
  intro vY
  exact .both (.entry Slot.top.wk.wk.wk.wk Slot.top.wk .top) (.mem Slot.top.wk.wk .top)

theorem fineAt (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (fine a b c) (Fine r x y z) := by
  unfold fine onSet inSet Fine
  apply View.all
  intro vA
  apply View.imp
  · exact .mem .top hc.wk
  apply View.ex
  intro vX
  apply View.both
  · exact .mem .top hb.wk.wk
  apply View.all
  intro vR
  exact .iff (.mem .top Slot.top.wk) (.both (.mem .top ha.wk.wk.wk) (.mem Slot.top.wk.wk .top))

theorem normalAt (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (normal a b c) (Normal r x y z) := by
  unfold normal onSet inSet Normal
  apply View.all
  intro vF
  apply View.imp
  · exact .mapsTo .top hc.wk hb.wk
  apply View.ex
  intro vX
  apply View.both
  · exact .mem .top hb.wk.wk
  apply View.all
  intro vR
  apply View.iff
  · exact .mem .top Slot.top.wk
  apply View.both
  · exact .mem .top ha.wk.wk.wk
  apply View.all
  intro vA
  apply View.imp
  · exact .mem .top Slot.top.wk
  apply View.ex
  intro vY
  exact .both (.entry Slot.top.wk.wk.wk.wk Slot.top.wk .top) (.mem Slot.top.wk.wk .top)

#print axioms ultrafilter
#print axioms intersections
end View
end LTF.HUGE.Standard.Template
