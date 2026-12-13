import LTF.UG2.Column.Assemble

/-! Select a common rank and its image for the fixed right factor 41.
The construction uses a square obtained from the rank assumptions
alone. In particular it can be used while proving closure of the table.
The codomain stage is rebound to 290 before further relativization. -/
namespace LTF.UG2.Column
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry
open Height (F D i)
open Descent (edge)
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def premises := conj carrierData (conj Height.source (conj (Stage.elt 41) (coords 41)))
def actual := conj ((valid 108 1).change 107 290) (agrees F 108)
def inputs := conj (mem 116 D) (conj (mem 117 D) (mem 118 D))
def lim := OpenB.read (B.EmbeddingFormula.limit (116 : Fin 140))
def sample := conj representative (conj actual (conj inputs
  (conj (layer 116 117) (conj lim (conj (piece 41 117 118)
    (conj (edge F 116 i) (conj (edge F 118 Height.B) (mem 27 i))))))))
def names := [F,290,108,116,117,118,i,Height.B]
def result := Height.block names sample

private def atLevel : Rule layered (imp Interpolation.condition inputs) := by
  let Γ := [Interpolation.condition,layered]
  have l : Seq Γ layered := Seq.top.weak
  have c : Seq Γ Interpolation.condition := Seq.top
  have a : Seq Γ (imp (mem 116 27) (mem 116 D)) :=
    ((Seq.mp.liftTree Interpolation.below).mp l).inst 116 (by decide)
  have b : Seq Γ (imp (layer 116 117) (conj (mem 117 D) (Endpoint.trans 117))) :=
    (((Seq.mp.liftTree Square.layerFacts).mp l).inst 116 (by decide)).inst 117 (by decide)
  have d := (((Seq.mp.liftTree Interpolation.cutSmall).mp l).mp c.first).mp
    c.second.second.first.first
  exact (Seq.pair (a.mp c.first.first) (Seq.pair (b.mp c.first).first d)).intro.intro.proof

private def raw := conj representative (conj Interpolation.actual (conj inputs
  (conj (layer 116 117) (conj lim (conj (piece 41 117 118)
    (conj (edge F 116 i) (conj (edge F 118 Height.B) (mem 27 i))))))))

private def retain : Seq [Interpolation.condition,Interpolation.opened] result := by
  let Γ := [Interpolation.condition,Interpolation.opened]
  have t : Seq Γ Interpolation.opened := Seq.top.weak
  have c : Seq Γ Interpolation.condition := Seq.top
  have l : Seq Γ layered := t.first.first.first.first.first.first
  have m := ((Seq.mp.liftTree atLevel).mp l).mp c
  have s := t.second.second.first.second
  have w := c.second.second.first
  have z : Seq Γ raw := Seq.pair s.first.first (Seq.pair s.second.second.first
    (Seq.pair m (Seq.pair c.first (Seq.pair c.second.first (Seq.pair w.first
      (Seq.pair w.second.first (Seq.pair w.second.second c.second.second.second)))))))
  have e := Seq.witness 108 (Seq.witness 116 (Seq.witness 117 (Seq.witness 118
    (Seq.witness i (Seq.witness Height.B z)))))
  let q := Height.block [108,116,117,118,i,Height.B] sample
  have a : Seq Γ (ex 290 q) := by
    apply Seq.deny e.weak
    exact (Seq.top (p := all 290 (neg q))).inst 107 (by decide +kernel)
  exact Seq.witness F a

private def fromOpening : Rule Interpolation.opened result := by
  have m := Height.unpack Interpolation.sampleSlots retain (by decide +kernel)
  have w : Seq [Interpolation.opened] Interpolation.raised := ⟨Interpolation.choose⟩
  exact (m.intro.mp w).intro.proof

def start : Rule (conj carrierData (conj Height.source (conj (Stage.elt 41) (coords 41))))
    (Height.block [F,290,108,116,117,118,i,Height.B] sample) := by
  have h : Seq [premises] premises := Seq.top
  have p : Seq [premises] basis := Seq.pair h.first h.second.second
  have c := ((Seq.mp.liftTree Interpolation.openSource).mp p).spec.spec.mp h.second.first
  have a : Seq [Interpolation.opened] result := ⟨fromOpening⟩
  have v := Height.unpack Interpolation.openingNames a (by decide +kernel)
  exact ((Seq.mp.liftTree v.intro.proof).mp c).intro.proof

end LTF.UG2.Column
