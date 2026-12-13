import LTF.UG2.Certificate
import LTF.UG2.PackNames

/-! G14. Convert the five observed edges into entries of the restricted
elementary graph. The two four-parameter tests agree on their common
arguments. -/
namespace LTF.UG2.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (F D K V small i j)
open Descent (edge)
open EntryCanon (query)

set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

def elementaryAt (e v : Nat) := ((OpenB.elementary.change 5 e).change 3 D).change 4 v
def points (g a b c d x y z w : Nat) :=
  conj (conj (mem a D) (conj (mem b D) (conj (mem c D) (mem d D))))
    (conj (query g a x) (conj (query g b y) (conj (query g c z) (query g d w))))
def mainPoints := points 108 116 117 small 119 i V j K
def lastPoints := points 108 117 118 119 119 V Height.B K K
def backPoints := points 92 116 117 118 118 116 117 118 118

def forwards : Rule actual (elementaryAt 108 290) := by
  have h : Seq [actual] actual := Seq.top
  have m : Seq [actual] (elementaryAt 108 290) :=
    PackNames.checked h.first.second.second.second.first
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact m.intro.proof

def backwards : Rule frame (elementaryAt 92 91) := by
  have h : Seq [frame] frame := Seq.top
  have m : Seq [frame] (elementaryAt 92 91) :=
    PackNames.checked h.second.first (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact m.intro.proof

def observed : Rule actual (imp locations (imp observations (conj mainPoints lastPoints))) := by
  let Γ := [observations,locations,actual]
  have h : Seq Γ actual := Seq.top.weak.weak
  have d : Seq Γ locations := Seq.top.weak
  have o : Seq Γ observations := Seq.top
  have f := (Seq.mp.liftTree (Δ := Γ) (.generalize 20 (.generalize 21
    (.generalize 22 EntryCanon.canonical)))).inst 108 (by decide)
  have a0 := (h.second.inst 116 (by decide)).mp d.first
  have q0 : Seq Γ (query 108 116 i) :=
    ((f.inst 116 (by decide)).inst i (by decide)).second.mp
      ((a0.inst i (by decide)).first.mp o.first)
  have a1 := (h.second.inst 117 (by decide)).mp d.second.first
  have q1 : Seq Γ (query 108 117 V) :=
    ((f.inst 117 (by decide)).inst V (by decide)).second.mp
      ((a1.inst V (by decide)).first.mp o.second.second.second.second)
  have a2 := (h.second.inst small (by decide)).mp d.second.second.first
  have q2 : Seq Γ (query 108 small j) :=
    ((f.inst small (by decide)).inst j (by decide)).second.mp
      ((a2.inst j (by decide)).first.mp o.second.second.first)
  have a3 := (h.second.inst 119 (by decide)).mp d.second.second.second.first
  have q3 : Seq Γ (query 108 119 K) :=
    ((f.inst 119 (by decide)).inst K (by decide)).second.mp
      ((a3.inst K (by decide)).first.mp o.second.second.second.first)
  have a4 := (h.second.inst 118 (by decide)).mp d.second.second.second.second
  have q4 : Seq Γ (query 108 118 Height.B) :=
    ((f.inst 118 (by decide)).inst Height.B (by decide)).second.mp
      ((a4.inst Height.B (by decide)).first.mp o.second.first)
  have m : Seq Γ mainPoints := Seq.pair
    (Seq.pair d.first (Seq.pair d.second.first
      (Seq.pair d.second.second.first d.second.second.second.first)))
    (Seq.pair q0 (Seq.pair q1 (Seq.pair q2 q3)))
  have n : Seq Γ lastPoints := Seq.pair
    (Seq.pair d.second.first (Seq.pair d.second.second.second.second
      (Seq.pair d.second.second.second.first d.second.second.second.first)))
    (Seq.pair q1 (Seq.pair q4 (Seq.pair q3 q3)))
  exact (Seq.pair m n).intro.intro.intro.proof

def identityPoints : Rule frame (imp inputs backPoints) := by
  let Γ := [inputs,frame]
  have h : Seq Γ frame := Seq.top.weak
  have d : Seq Γ inputs := Seq.top
  have t := h.first.second.first.second
  have f := (Seq.mp.liftTree (Δ := Γ) (.generalize 20 (.generalize 21
    (.generalize 22 EntryCanon.canonical)))).inst 92 (by decide)
  have q0 : Seq Γ (query 92 116 116) :=
    ((f.inst 116 (by decide)).inst 116 (by decide)).second.mp
      ((t.inst 116 (by decide)).mp d.first)
  have q1 : Seq Γ (query 92 117 117) :=
    ((f.inst 117 (by decide)).inst 117 (by decide)).second.mp
      ((t.inst 117 (by decide)).mp d.second.first)
  have q2 : Seq Γ (query 92 118 118) :=
    ((f.inst 118 (by decide)).inst 118 (by decide)).second.mp
      ((t.inst 118 (by decide)).mp d.second.second)
  have z : Seq Γ backPoints := Seq.pair
    (Seq.pair d.first (Seq.pair d.second.first (Seq.pair d.second.second d.second.second)))
    (Seq.pair q0 (Seq.pair q1 (Seq.pair q2 q2)))
  exact z.intro.intro.proof

end LTF.UG2.Small
