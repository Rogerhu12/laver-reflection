import LTF.HUGE.Set.Tables
import LTF.HUGE.Set.Ordinals

/-! The domain of an assignment is the actual internal width. Both tables and the transported assignment precede quantification over formulas. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

theorem transPort (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) (hd : Slot i s d u) :
    View r i s (transport a b c d) (∀ t, r t y → ∃ l j, G.Reads r z t l ∧ G.Reads r u t j ∧ G.Reads r x l j) := by
  unfold transport onSet ex₂
  apply View.all
  intro vI
  apply View.imp
  · exact .mem .top hb.wk
  apply View.ex
  intro vX
  apply View.ex
  intro vY
  exact .both (.entry hc.wk.wk.wk Slot.top.wk.wk Slot.top.wk) (.both (.entry hd.wk.wk.wk Slot.top.wk.wk .top) (.entry ha.wk.wk.wk Slot.top.wk .top))

def Elementary (r : X → X → Prop) (e V W : X) :=
  G.MapsTo r e V W ∧ ∀ n, B.ArithGraph.InOmega r n →
    ∃ L S Tt, TOP2.Language r n L ∧ TOP2.FullTable r n V L S ∧ TOP2.FullTable r n W L Tt ∧
      G.Internal.Agreement r e n V W L S Tt

theorem elem (Z : ZFC r) (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (elementary a b c) (Elementary r x y z) := by
  unfold elementary ex₃ ex₂ onSet Elementary G.Internal.Agreement
  apply View.both
  · exact .mapsTo ha hb hc
  apply View.all
  intro vNn
  apply View.imp
  · exact .natural Z .top
  apply View.ex
  intro vL
  apply View.ex
  intro vR
  apply View.ex
  intro vU
  apply View.both
  · exact .lang Slot.top.wk.wk.wk Slot.top.wk.wk
  apply View.both
  · exact .satLang Slot.top.wk.wk.wk hb.wk.wk.wk.wk Slot.top.wk.wk Slot.top.wk
  apply View.both
  · exact .satLang Slot.top.wk.wk.wk hc.wk.wk.wk.wk Slot.top.wk.wk .top
  apply View.all
  intro vSx
  apply View.imp
  · exact .mapsTo .top Slot.top.wk.wk.wk.wk hb.wk.wk.wk.wk.wk
  apply View.ex
  intro vY
  apply View.both
  · exact .mapsTo .top Slot.top.wk.wk.wk.wk.wk hc.wk.wk.wk.wk.wk.wk
  apply View.both
  · exact .transPort ha.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk Slot.top.wk .top
  apply View.all
  intro vP
  exact .imp (.mem .top Slot.top.wk.wk.wk.wk.wk) (.iff (.entry Slot.top.wk.wk.wk.wk .top Slot.top.wk.wk) (.entry Slot.top.wk.wk.wk .top Slot.top.wk))

theorem elem_iff (h : ∀ n, r n w ↔ B.ArithGraph.InOmega r n) :
    Elementary r x y z ↔ G.Internal.Elementary r (TOP2.internalForms r) w x y z :=
  ⟨fun ⟨m,g⟩ => ⟨m,fun n t => g n ((h n).mp t)⟩,
    fun ⟨m,g⟩ => ⟨m,fun n t => g n ((h n).mpr t)⟩⟩

#print axioms elem
end View
end LTF.HUGE.Standard.Template
