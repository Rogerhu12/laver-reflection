import LTF.UG3.Certificate

/-! Once the two small witnesses are in the lower rank, choose the
    images of the bound, the graph, and the rank level under the very
    same F already used for the index and the segment. -/
namespace LTF.UG3.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (F D K V small i j)
open Descent (edge)
open Interpolation (opened condition witnesses)
open Narrow (fresh)
set_option maxRecDepth 8192

def preserves := all small (all 119 (imp (body D)
  (all j (all K (all V (imp images high))))))
def reflectAt := imp (existsIn 91) (existsIn D)

def imagePositions := conj (mem small D) (conj (mem 119 D) (mem 117 D))
def imageNames := [j,K,V]
def chooseImages : Rule Square.onDomain (imp imagePositions (Height.block imageNames images)) := by
  let Γ := [imagePositions,Square.onDomain]
  have p : Seq Γ imagePositions := Seq.top
  have h : Seq Γ Square.onDomain := Seq.top.weak
  have u : Seq Γ (imp (mem small D) (ex 123 (edge F small 123))) := h.inst small (by decide)
  have v : Seq Γ (imp (mem 119 D) (ex 123 (edge F 119 123))) := h.inst 119 (by decide)
  have w : Seq Γ (imp (mem 117 D) (ex 123 (edge F 117 123))) := h.inst 117 (by decide)
  have a : Seq Γ (ex j (edge F small j)) := Alpha.convert (u.mp p.first) (by decide)
  have b : Seq Γ (ex K (edge F 119 K)) := Alpha.convert (v.mp p.second.first) (by decide)
  have c : Seq Γ (ex V (edge F 117 V)) := Alpha.convert (w.mp p.second.second) (by decide)
  have r : Seq Γ (Height.block imageNames images) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx c.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness j (Seq.witness K (Seq.witness V
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact r.intro.intro.proof

def underMap : Rule opened (imp condition (imp preserves (imp (existsIn D) witnesses))) := by
  let Γ := [body D,preserves,condition,opened]
  have h : Seq Γ (body D) := Seq.top
  have u : Seq Γ preserves := Seq.top.weak
  have c : Seq Γ condition := Seq.top.weak.weak
  have o : Seq Γ opened := Seq.top.weak.weak.weak
  have r0 := ((Seq.mp.liftTree ticketCarrier).mp o.first).first.first
  have l := r0.first.first
  have d : Seq Γ (imp (layer 116 117) (conj (mem 117 D) (Endpoint.trans 117))) :=
    (((Seq.mp.liftTree Square.layerFacts).mp l).inst 116 (by decide)).inst 117 (by decide)
  have p : Seq Γ imagePositions := Seq.pair h.first (Seq.pair h.second.first (d.mp c.first).first)
  have t : Seq Γ Square.onDomain := o.second.second.first.second.second.second.second.second
  have a := ((Seq.mp.liftTree chooseImages).mp t).mp p
  have k := (((Seq.mp.liftTree collect).mp r0).mp c.second.second.second).mp h
  have m := (u.spec.spec.mp h).spec.spec.spec
  have z : Seq (images::Γ) witnesses := (k.weak.mp Seq.top).mp (m.weak.mp Seq.top)
  have r := (Height.unpack imageNames z (by decide +kernel)).intro.mp a
  exact (Height.unpack [small,119] r (by decide +kernel)).intro.intro.intro.intro.proof

def afterReflection : Rule opened (imp condition (imp preserves
    (imp reflectAt (imp (existsIn 91) witnesses)))) := by
  let Γ := [existsIn 91,reflectAt,preserves,condition,opened]
  have o : Seq Γ opened := Seq.top.weak.weak.weak.weak
  have t : Seq Γ reflectAt := Seq.top.weak
  have m := (((Seq.mp.liftTree underMap).mp o).mp Seq.top.weak.weak.weak).mp Seq.top.weak.weak
  exact (m.mp (t.mp Seq.top)).intro.intro.intro.intro.intro.proof

end LTF.UG3.Small
