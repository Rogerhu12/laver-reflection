import LTF.HUGE.Seed.Concentration

/-! Internal definitions used for separation and induction. In particular the order type is tested by a set bijection with the trace, not by ordering the external points. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

namespace Define

theorem maps : Formula₃ r (MapsTo r) := by
  intro Γ inst f a b F A B
  unfold MapsTo
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top F.wk)
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem SlotVar.top.wk A.wk.wk.wk) (.op SlotVar.top.wk .top SlotVar.top.wk.wk)
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top A.wk)
    apply TypedPure.ex
    apply TypedPure.both (.reads F.wk.wk SlotVar.top.wk .top)
    apply TypedPure.all
    exact .imp (.reads F.wk.wk.wk SlotVar.top.wk.wk .top) (.eq .top SlotVar.top.wk)
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.reads F.wk.wk SlotVar.top.wk .top) (.mem .top B.wk.wk)

theorem bijection : Formula₃ r (Bijection r) := by
  intro Γ inst f a b F A B
  unfold Bijection
  apply TypedPure.both
  · apply TypedPure.both (maps F A B)
    apply TypedPure.all
    apply TypedPure.imp (.mem .top B.wk)
    apply TypedPure.ex
    exact .both (.mem .top A.wk.wk) (.reads F.wk.wk .top SlotVar.top.wk)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top A.wk)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top A.wk.wk)
  apply TypedPure.all
  exact .imp (.both (.reads F.wk.wk.wk SlotVar.top.wk.wk .top)
    (.reads F.wk.wk.wk SlotVar.top.wk .top)) (.eq SlotVar.top.wk.wk SlotVar.top.wk)

theorem card (w : X) : Unary r (CardinalAbove r w) := by
  intro Γ inst a A
  unfold CardinalAbove
  apply TypedPure.both (Base.ordinalPure A)
  apply TypedPure.both (.mem (.param w) A)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top A.wk)
  apply TypedPure.neg
  apply TypedPure.ex
  exact bijection .top SlotVar.top.wk A.wk.wk

theorem traceType : Formula₃ r (TraceType r) := by
  intro Γ inst x b k H B K
  unfold TraceType
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.both
  · apply TypedPure.all
    exact .iff' (.mem .top SlotVar.top.wk.wk)
      (.both (.mem .top H.wk.wk.wk) (.mem .top B.wk.wk.wk))
  apply TypedPure.both (bijection .top K.wk.wk SlotVar.top.wk)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top K.wk.wk.wk)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top K.wk.wk.wk.wk)
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.both (.reads SlotVar.top.wk.wk.wk.wk SlotVar.top.wk.wk.wk SlotVar.top.wk)
    (.reads SlotVar.top.wk.wk.wk.wk SlotVar.top.wk.wk .top))
    (.iff' (.mem SlotVar.top.wk.wk.wk SlotVar.top.wk.wk) (.mem SlotVar.top.wk .top))

theorem allTraces (K n : X) : TypedPure r id (AllTraces r K n) := by
  unfold AllTraces Hit
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.param n))
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (Arithmetic.nextDef SlotVar.top.wk.wk.wk SlotVar.top.wk.wk)
    (.both (.reads (.param K) SlotVar.top.wk.wk.wk SlotVar.top.wk)
      (.both (.reads (.param K) SlotVar.top.wk.wk .top)
        (traceType SlotVar.root.wk.wk.wk.wk .top SlotVar.top.wk)))

#print axioms card
#print axioms allTraces
end Define

end LTF.HUGE.Standard.Seed
