import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseTransfer
import LTF.CHOICE.Check

/-! Simultaneous transfer of an entire bisimulation certificate. Quantifiers
over new conditions and names use the target witness test. -/
namespace LTF.CHOICE.Poset
open G Collapse
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {P : Poset r} {Q : Poset s}

structure Transport (P : Poset r) (Q : Poset s) (i : X → Y) : Prop where
  map : TVMap r s i
  base : i P.base = Q.base
  graph : i P.graph = Q.graph

end LTF.CHOICE.Poset

namespace LTF.CHOICE.Poset.Transport
open G Collapse
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {P : Poset r} {Q : Poset s}
variable (E : Transport P Q i)
  {a b c d : Γ → X} {u v w t : Δ → Y}
include E

theorem carrier : Term i m (fun _ => P.base) (fun _ => Q.base) := by
  rw [← E.base]
  exact .param _

theorem orderGraph : Term i m (fun _ => P.graph) (fun _ => Q.graph) := by
  rw [← E.graph]
  exact .param _

theorem below (x : Term i m a u) (y : Term i m b v) :
    Aligned s i m (fun e => P.Below (a e) (b e)) (fun e => Q.Below (u e) (v e)) :=
  .both (E.map.mem x E.carrier) (E.map.reads E.orderGraph x y)

theorem active (x : Term i m a u) (p : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun e => P.Active (a e) (b e) (c e))
      (fun e => Q.Active (u e) (v e) (w e)) := by
  unfold Active
  apply E.map.ex
  exact .both (E.map.mem .top E.carrier)
    (.both (E.map.reads (.wk x) (.wk z) .top) (E.map.reads E.orderGraph (.wk p) .top))

theorem cell (h : Term i m a u) (p : Term i m b v) (x : Term i m c w) (y : Term i m d t) :
    Aligned s i m (fun e => Cell r (a e) (b e) (c e) (d e))
      (fun e => Cell s (u e) (v e) (w e) (t e)) := by
  unfold Cell
  apply E.map.ex
  exact .both (E.map.reads (.wk h) (.wk p) .top) (E.map.op (.wk x) (.wk y) .top)

theorem matching (h : Term i m a u) (p : Term i m b v) (x : Term i m c w) (y : Term i m d t) :
    Aligned s i m (fun e => P.Match (Cell r (a e)) (b e) (c e) (d e))
      (fun e => Q.Match (Cell s (u e)) (v e) (w e) (t e)) := by
  unfold Match
  apply E.map.all
  apply Aligned.imp (E.below .top (.wk p))
  apply E.map.all
  apply Aligned.imp (E.active (.wk (.wk x)) (.wk .top) .top)
  apply E.map.ex
  apply E.map.ex
  exact .both (E.below (.wk .top) (.wk (.wk (.wk .top))))
    (.both (E.active (.wk (.wk (.wk (.wk y)))) (.wk .top) .top)
      (E.cell (.wk (.wk (.wk (.wk h)))) (.wk .top) (.wk (.wk .top)) .top))

theorem certificate (h : Term i m a u) :
    Aligned s i m (fun e => P.Certificate (a e)) (fun e => Q.Certificate (u e)) := by
  unfold Certificate Bisim
  apply E.map.all
  apply E.map.all
  apply E.map.all
  have z := Term.wk (Term.wk (Term.wk h))
  exact .imp (E.cell z (.wk (.wk .top)) (.wk .top) .top)
    (.both (E.matching z (.wk (.wk .top)) (.wk .top) .top)
      (E.matching z (.wk (.wk .top)) .top (.wk .top)))

theorem equates (p : Term i m a u) (x : Term i m b v) (y : Term i m c w) :
    Aligned s i m (fun e => P.Equates (a e) (b e) (c e))
      (fun e => Q.Equates (u e) (v e) (w e)) := by
  unfold Equates
  apply E.map.ex
  exact .both (E.certificate .top) (E.cell .top (.wk p) (.wk x) (.wk y))

#print axioms equates
end LTF.CHOICE.Poset.Transport
