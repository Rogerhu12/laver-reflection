import LTF.UG2.Decrease
import LTF.UG2.Closure
import LTF.UG2.LowSupply
import LTF.UG2.HighExit
import LTF.UG2.HighWindow
import LTF.UG2.Rooms

/-! G14. The comparison map, its value on a cut, the small graph
and its three further images are chosen in that order. All witnesses
are eliminated before the product is passed to the curried table. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry
open Height (F D i V small j K)
open GuardedDrop (traceData)
open Descent (edge)
open LTF.UG2.Relation (fresh)
set_option maxRecDepth 32768

namespace Product

private def chosen := conj Closure.origin Column.sample
def lower := ex 2 (conj (edge K 27 2) (mem 2 1))
def evidence := conj traceData lower
private def target := Height.block Closure.localNames evidence

private def obtainSmall : Rule chosen (Small.witnesses D) := by
  have h : Seq [chosen] chosen := Seq.top
  have c := h.first.first
  have l := c.first.first.first.first
  have k := h.second.second.second.second
  have z : Seq [chosen] LowProof.condition :=
    Seq.pair k.first (Seq.pair k.second.first k.second.second.first)
  have r := ((Seq.mp.liftTree LowProof.supply).mp c).mp ((Seq.mp.liftTree Absolute.bigRoom).mp l)
  have w := (r.mp h.first.second.second.first).mp z
  have a := ((Seq.mp.liftTree Small.reflectWitness).mp c.first.first).mp h.second.second.second.first
  have d : Seq [Small.inside 91,chosen] (Small.witnesses D) := a.weak.mp Seq.top
  exact ((Height.unpack [small,119] d (by decide +kernel)).intro.mp w).intro.proof

private def prepared := conj chosen (Small.inside D)
private def loc : Rule prepared Small.locations := by
  have h : Seq [prepared] prepared := Seq.top
  have d : Seq [prepared] Small.inputs := h.first.second.second.second.first
  exact (Seq.pair d.first (Seq.pair d.second.first
    (Seq.pair h.second.first (Seq.pair h.second.second.first d.second.second)))).intro.proof

private def values : Rule prepared (Height.block [j,K,V] Small.images) := by
  have h : Seq [prepared] prepared := Seq.top
  have q := (Seq.mp.liftTree Column.Square.totalF).mp
    (Seq.pair h.first.first.first.first.second h.first.second.first.first)
  have b := (Seq.mp.liftTree loc).mp h
  have f : Seq [prepared] (ex j (edge F small j)) :=
    Alpha.convert ((q.inst small (by decide)).mp b.second.second.first) (by decide)
  have g : Seq [prepared] (ex K (edge F 119 K)) :=
    Alpha.convert ((q.inst 119 (by decide)).mp b.second.second.second.first) (by decide)
  have v : Seq [prepared] (ex V (edge F 117 V)) :=
    Alpha.convert ((q.inst 117 (by decide)).mp b.second.first) (by decide)
  have z : Seq [prepared] (Height.block [j,K,V] Small.images) := by
    apply Seq.obtainEx f _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx g.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx v.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness j (Seq.witness K (Seq.witness V
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact z.intro.proof

private def Γ := [Small.images,prepared]

private def lifted : Seq Γ target := by
  have b : Seq Γ prepared := Seq.top.weak
  have m : Seq Γ Closure.origin := b.first.first
  have h : Seq Γ Column.sample := b.first.second
  have a : Seq Γ Small.actual := h.second.first
  have l : Seq Γ layered := m.first.first.first.first.first
  have r := ((Seq.mp.liftTree Absolute.imageRoom).mp l).mp h
  have y := h.second.second.second.second.second.second
  have o : Seq Γ Small.observations := Seq.pair y.first (Seq.pair y.second.first Seq.top)
  have d := (Seq.mp.liftTree loc).mp b
  have t := (((Seq.mp.liftTree Absolute.mapped).mp a).mp d).mp o
  have f := (Seq.mp.liftTree Absolute.lifted).mp (Seq.pair l (Seq.pair a r))
  have x := ((f.mp d).mp o).mp b.second.second.second
  have k := t.second.second.second.first
  have e := ((((Seq.mp.liftTree HighProof.sampled).mp m.first).mp h).mp x).mp k
  have p := e.mp t.second.second.first
  have w := (Seq.mp.liftTree HighWindow.agreement).mp
    (Seq.pair m (Seq.pair h (Seq.pair x (Seq.pair o (Seq.pair k r)))))
  have basis : Seq Γ Column.basis := Seq.pair m.first m.second.second
  have guards := (Seq.mp.liftTree Column.sourceGuard).mp basis
  have g : Seq Γ (Height.clean 3) := (guards.spec.spec.mp m.second.first).first
  have z : Seq Γ traceData := Seq.pair (Seq.pair g h.first)
    (Seq.pair p.first (Seq.pair p.second (Seq.pair x.second.second.second.second.second w)))
  have a2 : Seq Γ lower :=
    ((((Seq.mp.liftTree HighProof.decrease).mp m.first).mp h).mp x).mp t.second.second.first
  exact Seq.witness F (Seq.witness V (Seq.witness K (Seq.witness Height.B (Seq.pair z a2))))

private def assemble : Rule chosen target := by
  have u := Height.unpack [j,K,V] lifted (by decide +kernel)
  have h : Seq [prepared] target := u.intro.mp ((Seq.mp.liftTree values).mp Seq.top)
  have a : Seq [Small.inside D,chosen] target :=
    (Seq.mp.liftTree h.intro.proof).mp (Seq.pair Seq.top.weak Seq.top)
  have r := Height.unpack [small,119] a (by decide +kernel)
  exact (r.intro.mp ((Seq.mp.liftTree obtainSmall).mp Seq.top)).intro.proof

def interpolateLower : Rule Closure.origin (Height.block Closure.localNames evidence) := by
  have y : Seq [Column.sample,Closure.origin] target :=
    (Seq.mp.liftTree assemble).mp (Seq.pair Seq.top.weak Seq.top)
  have d := Height.unpack Column.names y (by decide +kernel)
  exact (d.intro.mp ((Seq.mp.liftTree Column.start).mp Seq.top)).intro.proof

def interpolation : Rule Closure.origin (Height.block Closure.localNames traceData) :=
  U1.cut interpolateLower (Stage.liftEx F (Stage.liftEx V (Stage.liftEx K
    (Stage.liftEx Height.B (U1.project (p := traceData) (q := lower))))))

end Product

def closure : Rule products onCarrier := Closure.finish Product.interpolation

end LTF.UG2
