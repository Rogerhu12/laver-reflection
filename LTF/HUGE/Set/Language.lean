import LTF.HUGE.Set.Graph

/-! The five fixed constructor tags are actual finite ordinals. The language itself is internal. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

theorem fin (k : Nat) (ha : Slot i s a x) :
    View r i s (finiteZ k a) (B.IsNum r k x) := by
  induction k generalizing i s a x with
  | zero => exact empty ha
  | succ k ih =>
    rw [finiteZ,B.IsNum]
    apply View.ex
    intro t
    exact .both (ih .top) (.next .top ha.wk)

theorem un (k : Nat) (ha : Slot i s a x) (hb : Slot i s b y) :
    View r i s (unaryZ k a b) (H6.Atomic.Tagged r k x y) := by
  unfold unaryZ H6.Atomic.Tagged
  apply View.ex
  intro t
  exact .both (.fin k .top) (.op ha.wk .top hb.wk)

theorem bin (k : Nat) (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (binaryZ k a b c) (H6.Atomic.Node r k x y z) := by
  unfold binaryZ H6.Atomic.Node
  apply View.ex
  intro t
  exact .both (.op .top hb.wk hc.wk) (.un k ha.wk .top)

theorem closed (ha : Slot i s a x) (hb : Slot i s b y) :
    View r i s (closedUnder a b) (TOP2.Generated r x y) := by
  unfold closedUnder all₃ all₂ TOP2.Generated H6.Atomic.Generated
  apply View.both
  · apply View.all
    intro vI
    apply View.all
    intro vJ
    apply View.all
    intro vP
    exact .imp (.both (.mem Slot.top.wk.wk ha.wk.wk.wk) (.both (.mem Slot.top.wk ha.wk.wk.wk) (.either (.bin 0 .top Slot.top.wk.wk Slot.top.wk) (.bin 1 .top Slot.top.wk.wk Slot.top.wk)))) (.mem .top hb.wk.wk.wk)
  apply View.both
  · apply View.all
    intro vA
    apply View.all
    intro vP
    exact .imp (.both (.mem Slot.top.wk hb.wk.wk) (.un 2 .top Slot.top.wk)) (.mem .top hb.wk.wk)
  apply View.both
  · apply View.all
    intro vA
    apply View.all
    intro vB
    apply View.all
    intro vP
    exact .imp (.both (.mem Slot.top.wk.wk hb.wk.wk.wk) (.both (.mem Slot.top.wk hb.wk.wk.wk) (.bin 3 .top Slot.top.wk.wk Slot.top.wk))) (.mem .top hb.wk.wk.wk)
  apply View.all
  intro vI
  apply View.all
  intro vA
  apply View.all
  intro vP
  exact .imp (.both (.mem Slot.top.wk.wk ha.wk.wk.wk) (.both (.mem Slot.top.wk hb.wk.wk.wk) (.bin 4 .top Slot.top.wk.wk Slot.top.wk))) (.mem .top hb.wk.wk.wk)

theorem lang (ha : Slot i s a x) (hb : Slot i s b y) :
    View r i s (language a b) (TOP2.Language r x y) := by
  unfold language TOP2.Language
  apply View.both
  · exact .closed ha hb
  apply View.all
  intro vA
  exact .imp (.closed ha.wk .top) (.sub hb.wk .top)

#print axioms lang
end View
end LTF.HUGE.Standard.Template
