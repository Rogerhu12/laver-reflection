import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseBinder

/-! Ordered pairs and the relation of reading a map transfer
without assuming that the image is a transitive set. -/
namespace LTF.CHOICE.Collapse.TVMap
open LTF.G
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} (E : TVMap r s i)
  {a b c : Γ → X} {u v w : Δ → Y}
include E

theorem double (x : Term i m a u) (y : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun t => Double r (a t) (b t) (c t))
      (fun t => Double s (u t) (v t) (w t)) := by
  unfold Double
  apply E.all
  exact .iff' (E.mem .top (.wk z)) (.either (E.eq .top (.wk x)) (E.eq .top (.wk y)))

theorem op (x : Term i m a u) (y : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun t => OP r (a t) (b t) (c t))
      (fun t => OP s (u t) (v t) (w t)) := by
  unfold OP
  apply E.ex
  apply E.ex
  exact .both (E.double (.wk (.wk x)) (.wk (.wk x)) (.wk .top))
    (.both (E.double (.wk (.wk x)) (.wk (.wk y)) .top)
      (E.double (.wk .top) .top (.wk (.wk z))))

theorem reads (x : Term i m a u) (y : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun t => Reads r (a t) (b t) (c t))
      (fun t => Reads s (u t) (v t) (w t)) := by
  unfold Reads
  apply E.ex
  exact .both (E.mem .top (.wk x)) (E.op (.wk y) (.wk z) .top)

theorem maps (x : Term i m a u) (y : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun t => MapsTo r (a t) (b t) (c t))
      (fun t => MapsTo s (u t) (v t) (w t)) := by
  unfold MapsTo
  apply Aligned.both
  · apply E.all
    apply Aligned.imp (E.mem .top (.wk x))
    apply E.ex
    apply E.ex
    exact .both (E.mem (.wk .top) (.wk (.wk (.wk y))))
      (E.op (.wk .top) .top (.wk (.wk .top)))
  apply Aligned.both
  · apply E.all
    apply Aligned.imp (E.mem .top (.wk y))
    apply E.ex
    apply Aligned.both (E.reads (.wk (.wk x)) (.wk .top) .top)
    apply E.all
    exact .imp (E.reads (.wk (.wk (.wk x))) (.wk (.wk .top)) .top)
      (E.eq .top (.wk .top))
  apply E.all
  apply E.all
  exact .imp (E.reads (.wk (.wk x)) (.wk .top) .top) (E.mem .top (.wk (.wk z)))

#print axioms maps
end LTF.CHOICE.Collapse.TVMap
