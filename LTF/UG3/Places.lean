import LTF.UG3.CertificateTests
import LTF.UG3.Inheritance
import LTF.UG3.OrdinalImages

/-! All five source and target parameters are actual elements of
    the indicated ranks. The upper membership tests use F on its
    original domain, even when the chosen representative has junk
    elsewhere. -/
namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D i V j K F small)
open Small (imagePositions images)
open Interpolation (condition opened)
open Descent (edge)
set_option maxRecDepth 8192

def bothRanks : Rule layered (imp condition (conj (params D) (params 91))) := by
  let Γ := [condition,layered]
  have l : Seq Γ layered := Seq.top.weak
  have c : Seq Γ condition := Seq.top
  have v := (Seq.mp.liftTree Cofinal.readLevels).mp l
  have u : Seq Γ (ambient D) := Seq.pair v.first (Alpha.convert v.first (by decide))
  have w : Seq Γ (ambient 91) :=
    Seq.pair v.second.first (Alpha.convert v.second.first (by decide))
  have a : Seq Γ (imp (mem 116 27) (mem 116 D)) :=
    ((Seq.mp.liftTree Interpolation.below).mp l).inst 116 (by decide)
  have b : Seq Γ (imp (layer 116 117) (conj (mem 117 D) (Endpoint.trans 117))) :=
    (((Seq.mp.liftTree Square.layerFacts).mp l).inst 116 (by decide)).inst 117 (by decide)
  have x := a.mp c.first.first
  have y := (b.mp c.first).first
  have z := (((Seq.mp.liftTree Interpolation.cutSmall).mp l).mp c.first).mp
    c.second.second.first.first
  have h : Seq Γ (params D) := Seq.pair u (Seq.pair x (Seq.pair y z))
  have m : Seq Γ (mem D 91) := l.second.second.second.second.first
  have t := spaceEta v.second.first
  have s : Seq Γ (params 91) := Seq.pair w (Seq.pair ((t.down m).mp x)
    (Seq.pair ((t.down m).mp y) ((t.down m).mp z)))
  exact (Seq.pair h s).intro.intro.proof

def range := Interpolation.graphRange
def target := places 107 i V j K Height.B
def across := conj range (conj (ambient 107) (params D))
def coordinates := conj (edge F 116 i) (edge F 118 Height.B)

private def values : Rule across (imp coordinates (imp imagePositions (imp images target))) := by
  let Γ := [images,imagePositions,coordinates,across]
  have a : Seq Γ across := Seq.top.weak.weak.weak
  have c : Seq Γ coordinates := Seq.top.weak.weak
  have p : Seq Γ imagePositions := Seq.top.weak
  have m : Seq Γ images := Seq.top
  have d : Seq Γ (imp (mem 116 D) (imp (edge F 116 i) (mem i 107))) :=
    (a.first.inst 116 (by decide)).inst i (by decide)
  have d0 := (d.mp a.second.second.second.first).mp c.first
  have v : Seq Γ (imp (mem 117 D) (imp (edge F 117 V) (mem V 107))) :=
    (a.first.inst 117 (by decide)).inst V (by decide)
  have v0 := (v.mp p.second.second).mp m.second.second
  have b : Seq Γ (imp (mem small D) (imp (edge F small j) (mem j 107))) :=
    (a.first.inst small (by decide)).inst j (by decide)
  have b0 := (b.mp p.first).mp m.first
  have g : Seq Γ (imp (mem 119 D) (imp (edge F 119 K) (mem K 107))) :=
    (a.first.inst 119 (by decide)).inst K (by decide)
  have g0 := (g.mp p.second.first).mp m.second.first
  have s : Seq Γ (imp (mem 118 D) (imp (edge F 118 Height.B) (mem Height.B 107))) :=
    (a.first.inst 118 (by decide)).inst Height.B (by decide)
  have s0 := (s.mp a.second.second.second.second.second).mp c.second
  have w : Seq Γ target := Seq.pair a.second.first
    (Seq.pair d0 (Seq.pair v0 (Seq.pair b0 (Seq.pair g0 s0))))
  exact w.intro.intro.intro.intro.proof

def five : Rule opened (imp condition (imp imagePositions (imp images target))) := by
  let Γ := [condition,opened]
  have c : Seq Γ condition := Seq.top
  have o : Seq Γ opened := Seq.top.weak
  have l := ((Seq.mp.liftTree ticketCarrier).mp o.first).first.first.first.first
  have a : Seq Γ Interpolation.actual := o.second.second.first.second.second.second.first
  have u := (Seq.mp.liftTree Interpolation.highLevel).mp a.first
  have t := (Seq.mp.liftTree Interpolation.mapsInto).mp a
  have h := ((Seq.mp.liftTree bothRanks).mp l).mp c
  have z : Seq Γ across := Seq.pair t (Seq.pair
    (Seq.pair u (Alpha.convert u (by decide))) h.first)
  exact (((Seq.mp.liftTree values).mp z).mp c.second.second.first.second.first).intro.intro.proof

end LTF.UG3.Inward
