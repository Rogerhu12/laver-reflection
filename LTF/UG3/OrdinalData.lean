import LTF.UG3.Target

/-! Keep the image of the small graph, the image of the small height
    and the image of the actual segment together. The two domain
    comparisons and the pool test are derived after the lift. -/
namespace LTF.UG3.Interpolation
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Descent (edge)
open Height (D V K i j small F)
set_option maxRecDepth 8192

def graphImage := conj (mem 119 D) (edge F 119 K)
def restrictedMap := conj Narrow.long Narrow.localMap
def transfer := conj (Narrow.level 35 40) (conj Narrow.reaches
  (conj restrictedMap (Height.describes V Height.B K)))
def matchData := conj (earlier small j) (conj graphImage transfer)
def liftNames := [small,119,j,V,K]
def witnesses := Height.block liftNames matchData
def required := Height.block Height.names C2.Geometry.Before.body
def above := conj (mem 27 i) samePiece

private def smallGraph : Rule opened (imp graphImage (mem K 84)) := by
  let Γ := [graphImage,opened]
  have h : Seq Γ opened := Seq.top.weak
  have e : Seq Γ graphImage := Seq.top
  have v : Seq Γ actual := h.second.second.first.second.second.second.first
  have r : Seq Γ (imp (mem 119 D) (imp (edge F 119 K) (mem K 107))) :=
    ((Seq.mp.liftTree mapsInto).mp v).spec.inst K (by decide)
  have k : Seq Γ (imp (mem K 107) (mem K 84)) :=
    ((Seq.mp.liftTree Narrow.upper).mp h).inst K (by decide)
  exact (k.mp ((r.mp e.first).mp e.second)).intro.intro.proof

private def recover : Rule opened (imp imageBound (imp above (imp matchData
    (conj Height.ordinalData lifted)))) := by
  let Γ := [matchData,above,imageBound,opened]
  have m : Seq Γ matchData := Seq.top
  have b : Seq Γ above := Seq.top.weak
  have f : Seq Γ imageBound := Seq.top.weak.weak
  have o : Seq Γ opened := Seq.top.weak.weak.weak
  have s := m.second.second
  have d : Seq Γ Height.ordinalData := Seq.pair o.second.second.first.second.second.second.second.first
    (Seq.pair f (Seq.pair m.first (Seq.pair b.first s.second.first)))
  have p := ((Seq.mp.liftTree smallGraph).mp o).mp m.second.first
  have a : Seq Γ (Endpoint.trans i) := Alpha.convert s.first.first.first.first (by decide)
  have k := (((Seq.mp.liftTree Narrow.fromLift).mp o).mp d).mp
    (Seq.pair a (Seq.pair p s.second.second.first))
  have t := (Seq.mp.liftTree ticketCarrier).mp o.first
  have l : Seq Γ layered := t.first.first.first.first
  have u := (((Seq.mp.liftTree Narrow.lower).mp l).mp b.first).mp s.first
  have g : Seq Γ lifted := Seq.pair k (Seq.pair u s.second.second.second)
  exact (Seq.pair d g).intro.intro.intro.intro.proof

private def pack : Rule opened (imp imageBound (imp above (imp matchData required))) := by
  let Γ := [matchData,above,imageBound,opened]
  have o : Seq Γ opened := Seq.top.weak.weak.weak
  have b : Seq Γ above := Seq.top.weak
  have v := ((((Seq.mp.liftTree recover).mp o).mp Seq.top.weak.weak).mp b).mp Seq.top
  have d : Seq Γ C2.Geometry.Before.body := Seq.pair o.first (Seq.pair o.second.first
    (Seq.pair o.second.second.first.second.first.first
      (Seq.pair v.first (Seq.pair v.second b.second))))
  have w : Seq Γ required := Seq.witness F (Seq.witness small (Seq.witness i (Seq.witness j
    (Seq.witness V (Seq.witness K (Seq.witness Height.B d))))))
  exact w.intro.intro.intro.intro.proof

def afterLift : Rule opened (imp imageBound (imp above (imp witnesses required))) := by
  let Γ := [matchData,above,imageBound,opened]
  have v : Seq Γ required :=
    ((((Seq.mp.liftTree pack).mp Seq.top.weak.weak.weak).mp Seq.top.weak.weak).mp
      Seq.top.weak).mp Seq.top
  exact (Height.unpack liftNames v (by decide +kernel)).intro.intro.intro.intro.proof

end LTF.UG3.Interpolation
