import LTF.UG2.HighSegment
import LTF.UG2.TransferReading
import LTF.UG2.NestedLevels
import LTF.UG2.RegularMap

/-! Restrict both cuts to the smaller square. The ordinary agreement
and rank growth tests proved for the table apply to the restricted
map, so they apply to the two actual graph entries in this window. -/
namespace LTF.UG2.HighWindow
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry (layered layer piece pieceAt valid)
open Height (D V inSquare cell)
open Descent (edge)
open Focus (sub)
open TransferCell (same)
open TransferImage (pairs)
open Agreement (level)
open Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def behavior := conj Agreement.transport Agreement.sites

def tested : Rule (conj layered (valid 73 106)) behavior := by
  let p := conj layered (valid 73 106)
  have h : Seq [p] p := Seq.top
  have t := (Seq.mp.liftTree (InternalTests.transfer fixedTransfers)).mp h
  have f := (Seq.mp.liftTree RegularMap.total).mp h.second
  have a := (Seq.mp.liftTree RankGrowth.derive).mp
    (Seq.pair h.first (Seq.pair f t.second.second))
  exact (Seq.pair t.first a).intro.proof

private def cuts := conj (piece 41 117 118) (piece 41 121 17)
private def below := conj (sub 87 D) (conj (sub 87 117) (sub 87 121))
private def squares := conj (inSquare D) (conj (inSquare 117) (inSquare 121))

private def cover : Rule below (imp (inSquare 87) squares) := by
  let Γ := [inSquare 87,below]
  have q : Seq Γ (inSquare 87) := Seq.top
  have h : Seq Γ below := Seq.top.weak
  have a := Seq.pair ((h.first.inst 15 (by decide)).mp q.first)
    ((h.first.inst 16 (by decide)).mp q.second)
  have b := Seq.pair ((h.second.first.inst 15 (by decide)).mp q.first)
    ((h.second.first.inst 16 (by decide)).mp q.second)
  have c := Seq.pair ((h.second.second.inst 15 (by decide)).mp q.first)
    ((h.second.second.inst 16 (by decide)).mp q.second)
  exact (Seq.pair a (Seq.pair b c)).intro.intro.proof

private def overlap : Rule cuts (imp below (same 87 118 17)) := by
  let Γ := [inSquare 87,below,cuts]
  have c : Seq Γ cuts := Seq.top.weak.weak
  have t := ((Seq.mp.liftTree cover).mp (Seq.top.weak : Seq Γ below)).mp Seq.top
  have a := c.first.second.spec.spec.mp t.first
  have b := c.second.second.spec.spec.mp t.first
  have u : Seq Γ (iff (cell 118) (cell 17)) := Seq.pair
    (Seq.intro (b.second.weak.mp (Seq.pair t.second.second.weak
      (a.first.weak.mp Seq.top).second)))
    (Seq.intro (a.second.weak.mp (Seq.pair t.second.first.weak
      (b.first.weak.mp Seq.top).second)))
  exact (Seq.gen 15 (Seq.gen 16 u.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.intro.proof

private def levels := conj (level 117) (level 121)
private def bounds := conj (sub 117 D) (sub 121 D)
private def split := imp (neg (sub 121 117)) (sub 117 121)
private def readings := imp (neg (same 121 118 17)) (same 117 118 17)

private def nested : Rule layered (imp levels split) := by
  have h : Seq [layered] layered := Seq.top
  let p := all 121 (imp (level 121) split)
  have a : Seq [layered] (imp (level 117) p) :=
    ((Seq.mp.liftTree NestedLevels.allNested).mp h).inst 117 (by decide +kernel)
  have t : Seq [levels,layered] levels := Seq.top
  exact ((a.weak.mp t.first).spec.mp t.second).intro.intro.proof

private def choose : Rule cuts (imp bounds (imp split readings)) := by
  let Γ := [neg (same 121 118 17),split,bounds,cuts]
  have h : Seq Γ cuts := Seq.top.weak.weak.weak
  have b : Seq Γ bounds := Seq.top.weak.weak
  have s : Seq Γ split := Seq.top.weak
  have l : Seq Γ (imp (conj (sub 121 D) (conj (sub 121 117) (sub 121 121)))
      (same 121 118 17)) :=
    ((Seq.mp.liftTree (.generalize 87 overlap)).inst 121 (by decide +kernel)).mp h
  have r : Seq Γ (imp (conj (sub 117 D) (conj (sub 117 117) (sub 117 121)))
      (same 117 118 17)) :=
    ((Seq.mp.liftTree (.generalize 87 overlap)).inst 117 (by decide +kernel)).mp h
  have j : Seq Γ (sub 121 121) := Seq.gen 84 (Seq.self _) (fresh (by decide +kernel))
  have k : Seq Γ (sub 117 117) := Seq.gen 84 (Seq.self _) (fresh (by decide +kernel))
  have n : Seq Γ (neg (sub 121 117)) :=
    Seq.deny (l.weak.mp (Seq.pair b.second.weak (Seq.pair Seq.top j.weak))) Seq.top.weak
  exact (r.mp (Seq.pair b.first (Seq.pair k (s.mp n)))).intro.intro.intro.intro.proof

def values := conj (edge 73 117 V) (conj (edge 73 118 Height.B) (edge 73 17 18))
private def response := iff (cell Height.B) (cell 18)
private def destination := conj (edge 73 121 120) (sub 121 120)
private def view := conj (inSquare V) (inSquare 121)
private def shared := conj Agreement.transport (conj values (conj destination view))

private def liftBoth : Rule shared (imp readings response) := by
  let Γ := [neg response,readings,shared]
  have h : Seq Γ shared := Seq.top.weak.weak
  have s : Seq Γ readings := Seq.top.weak
  have d := h.second.second.first
  have q := h.second.second.second
  have v := h.second.first
  have a : Seq Γ (imp (conj (edge 73 121 120)
      (conj (edge 73 118 Height.B) (edge 73 17 18)))
      (imp (same 121 118 17) (same 120 Height.B 18))) :=
    (((((h.first.inst 121 (by decide)).inst 118 (by decide)).inst 17 (by decide)).inst 120
      (by decide)).inst Height.B (by decide)).inst 18 (by decide)
  have b : Seq Γ (imp values (imp (same 117 118 17) (same V Height.B 18))) :=
    (((((h.first.inst 117 (by decide)).inst 118 (by decide)).inst 17 (by decide)).inst V
      (by decide)).inst Height.B (by decide)).inst 18 (by decide)
  have w := Seq.pair ((d.second.inst 15 (by decide)).mp q.second.first)
    ((d.second.inst 16 (by decide)).mp q.second.second)
  have l := a.mp (Seq.pair d.first v.second)
  have n : Seq Γ (neg (same 121 118 17)) :=
    Seq.deny ((l.weak.mp Seq.top).spec.spec.mp w.weak) Seq.top.weak
  have x := ((b.mp v).mp (s.mp n)).spec.spec.mp q.first
  exact (Seq.raa x Seq.top).intro.intro.proof

private def location (x : Fin 140) := imp (level x) (conj (mem x D)
  (conj (sub x D) (conj (Height.tests x pairs)
    (ex 84 (conj (edge 73 x 84) (all 87 (imp (mem 87 x) (mem 87 84))))))))

def compareCuts : Rule (conj layered behavior) (imp levels (imp cuts
    (imp values (imp view response)))) := by
  let p := conj layered behavior
  let Γ := [view,values,cuts,levels,p]
  have h : Seq Γ p := Seq.top.weak.weak.weak.weak
  have e : Seq Γ levels := Seq.top.weak.weak.weak
  have x : Seq Γ cuts := Seq.top.weak.weak
  have v : Seq Γ values := Seq.top.weak
  have q : Seq Γ view := Seq.top
  have a : Seq Γ (location 117) := h.second.second.inst 117 (by decide +kernel)
  have b : Seq Γ (location 121) := h.second.second.inst 121 (by decide +kernel)
  have j := a.mp e.first
  have k := b.mp e.second
  have z := ((Seq.mp.liftTree nested).mp h.first).mp e
  have u := (((Seq.mp.liftTree choose).mp x).mp (Seq.pair j.second.first k.second.first)).mp z
  have y : Seq Γ (ex 120 destination) := Alpha.convert k.second.second.second (by decide)
  have r : Seq Γ response := by
    apply Seq.obtainEx y _ (fresh (by decide +kernel)) (by decide)
    have w : Seq (destination::Γ) shared :=
      Seq.pair h.second.first.weak (Seq.pair v.weak (Seq.pair Seq.top q.weak))
    exact ((Seq.mp.liftTree liftBoth).mp w).mp u.weak
  exact r.intro.intro.intro.intro.intro.proof

end LTF.UG2.HighWindow
