import LTF.HUGE.Set.Language

/-! Atomic Tarski clauses and the one-coordinate change of assignment. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

theorem atom0 (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (atomClause a b c 0 eqZ) (H6.Atomic.Rule r 0 Eq x y z) := by
  unfold atomClause all₃ all₂ ex₂ H6.Atomic.Rule
  apply View.all
  intro i₁
  apply View.all
  intro i₂
  apply View.all
  intro l
  apply View.imp
  · exact .both (.mem Slot.top.wk.wk ha.wk.wk.wk)
      (.both (.mem Slot.top.wk ha.wk.wk.wk) (.bin 0 .top Slot.top.wk.wk Slot.top.wk))
  apply View.iff
  · exact .entry hb.wk.wk.wk .top hc.wk.wk.wk
  apply View.ex
  intro u₁
  apply View.ex
  intro u₂
  exact .both (.entry hc.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top.wk)
    (.both (.entry hc.wk.wk.wk.wk.wk Slot.top.wk.wk.wk .top) (.eq Slot.top.wk .top))

theorem atom1 (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (atomClause a b c 1 memZ) (H6.Atomic.Rule r 1 r x y z) := by
  unfold atomClause all₃ all₂ ex₂ H6.Atomic.Rule
  apply View.all
  intro i₁
  apply View.all
  intro i₂
  apply View.all
  intro l
  apply View.imp
  · exact .both (.mem Slot.top.wk.wk ha.wk.wk.wk)
      (.both (.mem Slot.top.wk ha.wk.wk.wk) (.bin 1 .top Slot.top.wk.wk Slot.top.wk))
  apply View.iff
  · exact .entry hb.wk.wk.wk .top hc.wk.wk.wk
  apply View.ex
  intro u₁
  apply View.ex
  intro u₂
  exact .both (.entry hc.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top.wk)
    (.both (.entry hc.wk.wk.wk.wk.wk Slot.top.wk.wk.wk .top) (.mem Slot.top.wk .top))

theorem agree (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (agreeExcept a b c) (TOP2.AgreesOff r x y z) := by
  unfold agreeExcept all₂ TOP2.AgreesOff
  apply View.all
  intro l
  apply View.all
  intro t
  apply View.imp
  · apply View.both
    · exact (eq ha.wk.wk Slot.top.wk).neg.changeProp ne_comm
    exact .entry hb.wk.wk Slot.top.wk .top
  exact .entry hc.wk.wk Slot.top.wk .top

theorem finiteMaps (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (maps a b c) (H6.FiniteGraph.Maps r x y z) :=
  (mapsTo ha hb hc).changeProp (TOP2.mapsTo_iff x y z)

#print axioms agree
end View
end LTF.HUGE.Standard.Template
