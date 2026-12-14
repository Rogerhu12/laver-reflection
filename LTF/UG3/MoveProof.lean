import LTF.UG3.MoveTests

/-! Apply the two transfer laws to the actual inclusion and the actual
    representative of F. The entries outside the verified domain of F
    are not used. -/
namespace LTF.UG3.Small
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open EntryCanon (query)
open Descent (edge)
open Height (D i V j F K small)
open Interpolation (condition opened)
open Relativize (rel)
set_option maxRecDepth 8192

open Narrow (fresh)
open Inward (params coordinates)

private def alone : Rule identity (imp (params D) diagonal) := by
  let Γ := [params D,identity]
  have a : Seq Γ (params D) := Seq.top
  have d : Seq Γ identity := Seq.top.weak
  have u := Tree.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))
  have m0 : Seq Γ (imp (mem 116 D) (edge 92 116 116)) := d.second.inst 116 (by decide)
  have a0 : Seq Γ (iff (query 92 116 116) (edge 92 116 116)) :=
    (((Seq.mp.liftTree u).inst 92 (by decide)).inst 116 (by decide)).inst 116 (by decide)
  have x0 := a0.second.mp (m0.mp a.second.first)
  have m1 : Seq Γ (imp (mem 117 D) (edge 92 117 117)) := d.second.inst 117 (by decide)
  have a1 : Seq Γ (iff (query 92 117 117) (edge 92 117 117)) :=
    (((Seq.mp.liftTree u).inst 92 (by decide)).inst 117 (by decide)).inst 117 (by decide)
  have x1 := a1.second.mp (m1.mp a.second.second.first)
  have m2 : Seq Γ (imp (mem 118 D) (edge 92 118 118)) := d.second.inst 118 (by decide)
  have a2 : Seq Γ (iff (query 92 118 118) (edge 92 118 118)) :=
    (((Seq.mp.liftTree u).inst 92 (by decide)).inst 118 (by decide)).inst 118 (by decide)
  have x2 := a2.second.mp (m2.mp a.second.second.second)
  exact (Seq.pair x0 (Seq.pair x1 (Seq.pair x2 x0))).intro.intro.proof

def reverseOn : Rule opened (imp condition reverseTest) := by
  let Γ := [condition,opened]
  have c : Seq Γ condition := Seq.top
  have o : Seq Γ opened := Seq.top.weak
  have f : Seq Γ frame := ((Seq.mp.liftTree ticketCarrier).mp o.first).first.first
  have p := (((Seq.mp.liftTree Inward.bothRanks).mp f.first.first).mp c).first
  have m := (Seq.mp.liftTree Arity.includeMap).mp f.second.first
  have d := ((Seq.mp.liftTree alone).mp f.first.second.first).mp p
  exact ((Seq.mp.liftTree pullLocal).mp (Seq.pair m d)).second.intro.intro.proof

private def action : Rule (agrees F 108) (all 60 (all 61 (imp (mem 60 D)
    (imp (edge F 60 61) (query 108 60 61))))) := by
  let Γ := [edge F 60 61,mem 60 D,agrees F 108]
  have d : Seq Γ (agrees F 108) := Seq.top.weak.weak
  have a : Seq Γ (imp (mem 60 D) (all 105 (iff (edge F 60 105) (edge 108 60 105)))) :=
    d.inst 60 (by decide)
  have b : Seq Γ (iff (edge F 60 61) (edge 108 60 61)) := (a.mp Seq.top.weak).inst 61 (by decide)
  have m : Seq Γ (iff (query 108 60 61) (edge 108 60 61)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 60 (by decide)).inst 61 (by decide)
  have v := m.second.mp (b.first.mp Seq.top)
  have w := Seq.gen 61 v.intro.intro (fresh (by decide))
  exact (Seq.gen 60 w (fresh (by decide))).intro.proof

private def available := conj (agrees F 108) (conj (params D) coordinates)

private def values : Rule available (imp imagePositions (imp images (conj tupleOne tupleTwo))) := by
  let Γ := [images,imagePositions,available]
  have g : Seq Γ available := Seq.top.weak.weak
  have p : Seq Γ imagePositions := Seq.top.weak
  have f : Seq Γ images := Seq.top
  have t := (Seq.mp.liftTree action).mp g.first
  have a0 : Seq Γ (imp (mem 116 D) (imp (edge F 116 i) (query 108 116 i))) :=
    (t.inst 116 (by decide)).inst i (by decide)
  have x0 := (a0.mp g.second.first.second.first).mp g.second.second.first
  have a1 : Seq Γ (imp (mem small D) (imp (edge F small j) (query 108 small j))) :=
    (t.inst small (by decide)).inst j (by decide)
  have x1 := (a1.mp p.first).mp f.first
  have a2 : Seq Γ (imp (mem 119 D) (imp (edge F 119 K) (query 108 119 K))) :=
    (t.inst 119 (by decide)).inst K (by decide)
  have x2 := (a2.mp p.second.first).mp f.second.first
  have a3 : Seq Γ (imp (mem 117 D) (imp (edge F 117 V) (query 108 117 V))) :=
    (t.inst 117 (by decide)).inst V (by decide)
  have x3 := (a3.mp p.second.second).mp f.second.second
  have a4 : Seq Γ (imp (mem 118 D) (imp (edge F 118 Height.B) (query 108 118 Height.B))) :=
    (t.inst 118 (by decide)).inst Height.B (by decide)
  have x4 := (a4.mp g.second.first.second.second.second).mp g.second.second.second
  have l : Seq Γ tupleOne := Seq.pair x0 (Seq.pair x1 (Seq.pair x2 x0))
  have r : Seq Γ tupleTwo := Seq.pair x0 (Seq.pair x3 (Seq.pair x4 x2))
  exact (Seq.pair l r).intro.intro.intro.proof

private def setup := conj MapCells.renamed available

private def forward : Rule setup moves := by
  let Γ := [images,imagePositions,setup]
  have h : Seq Γ setup := Seq.top.weak.weak
  have a := (((Seq.mp.liftTree values).mp h.second).mp Seq.top.weak).mp Seq.top
  have t := (Seq.mp.liftTree pushLocal).mp (Seq.pair h.first a)
  have w := Seq.gen V t.intro (fresh (by decide +kernel))
  have x := Seq.gen K w (fresh (by decide +kernel))
  have z := Seq.gen j x (fresh (by decide +kernel))
  have k := Seq.gen 119 z.intro (fresh (by decide +kernel))
  exact (Seq.gen small k (fresh (by decide +kernel))).intro.proof

def moveOn : Rule opened (imp condition moves) := by
  let Γ := [condition,opened]
  have c : Seq Γ condition := Seq.top
  have o : Seq Γ opened := Seq.top.weak
  have l := ((Seq.mp.liftTree ticketCarrier).mp o.first).first.first.first.first
  have d : Seq Γ Interpolation.actual := o.second.second.first.second.second.second.first
  have m := (Seq.mp.liftTree MapCells.lower).mp d.first.second.second.second.first
  have p := (((Seq.mp.liftTree Inward.bothRanks).mp l).mp c).first
  have a : Seq Γ available :=
    Seq.pair d.second (Seq.pair p c.second.second.first.second.first)
  exact ((Seq.mp.liftTree forward).mp (Seq.pair m a)).intro.intro.proof

def transported : Rule opened (imp condition transport) := by
  have o : Seq [condition,opened] opened := Seq.top.weak
  have l := ((Seq.mp.liftTree reverseOn).mp o).mp Seq.top
  have r := ((Seq.mp.liftTree moveOn).mp o).mp Seq.top
  exact (Seq.pair l r).intro.intro.proof

#print axioms transported
end LTF.UG3.Small
