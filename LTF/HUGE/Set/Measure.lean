import LTF.HUGE.Set.Cardinals
import LTF.HUGE.Set.Ultrafilter

/-! Six witnesses and every clause of the finite huge cardinal sentence. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

theorem support (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) (hd : Slot i s d u) :
    View r i s (concentrates a b c d) (Concentrates r x y z u) := by
  unfold concentrates inSet onSet ex₃ ex₂ Concentrates
  apply View.ex
  intro vX
  apply View.both
  · exact .mem .top hb.wk
  apply View.all
  intro vR
  apply View.iff
  · exact .mem .top Slot.top.wk
  apply View.both
  · exact .mem .top ha.wk.wk
  apply View.all
  intro vA
  apply View.imp
  · exact .mem .top hd.wk.wk.wk
  apply View.ex
  intro vJ
  apply View.ex
  intro vX'
  apply View.ex
  intro vY
  exact .both (.next Slot.top.wk.wk.wk Slot.top.wk.wk) (.both (.entry hc.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk) (.both (.entry hc.wk.wk.wk.wk.wk.wk Slot.top.wk.wk .top) (.traceType Slot.top.wk.wk.wk.wk .top Slot.top.wk)))

theorem hugeScheme (Z : ZFC r) (ha : Slot i s a x) :
    View r i s (huge a) (HasMeasure r x) := by
  unfold huge ex₃ ex₂ HasMeasure
  apply View.both
  · exact .natural Z ha
  apply View.both
  · exact .neg (.empty ha)
  apply View.ex
  intro vW
  apply View.ex
  intro vK
  apply View.ex
  intro vA
  apply View.ex
  intro vTt
  apply View.ex
  intro vI
  apply View.ex
  intro vU
  apply View.both
  · exact .omegaSet Z Slot.top.wk.wk.wk.wk.wk
  apply View.both
  · exact .orbits ha.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk.wk
  apply View.both
  · apply View.all
    intro vX
    exact .iff (.mem .top Slot.top.wk.wk) (.sub .top Slot.top.wk.wk.wk)
  exact .both (.ultrafilter Slot.top.wk .top) (.both (.intersections Slot.top.wk .top Slot.top.wk.wk.wk) (.both (.fineAt Slot.top.wk .top Slot.top.wk.wk) (.both (.normalAt Slot.top.wk .top Slot.top.wk.wk) (.support Slot.top.wk .top Slot.top.wk.wk.wk.wk ha.wk.wk.wk.wk.wk.wk))))

#print axioms hugeScheme
end View
end LTF.HUGE.Standard.Template

namespace LTF.HUGE.Standard.ZFC
open LaverReflection (N)
open EXPORT.SchemeCode.Reify (syntaxKit)
variable {X : Type} {r : X → X → Prop}

theorem measure (Z : ZFC r) (n : X) : MeasureAt r n ↔ HasMeasure r n := by
  have h : Template.Slot (N 1) (fun _ => n) (N 0) n := ⟨Nat.lt_succ_self 0,rfl⟩
  exact (Template.View.hugeScheme Z h).atForm
    (syntaxKit.hugeScheme (n := N 0) () (N 1)).property

#print axioms measure
end LTF.HUGE.Standard.ZFC
