/- Adapted for the G14 column construction from LTF/UG3/Raise.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Adjunction
import LTF.UG2.Column.Cross

/-! Choose the limit and take the two images before invoking any
    reflection of small graphs. The column and the representative have
    already been fixed by the outer source elimination. -/
namespace LTF.UG2.Column.Interpolation
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (i F)
open Descent (edge)
set_option maxRecDepth 8192

def lim := OpenB.read (B.EmbeddingFormula.limit (116 : Fin 140))
def higher := conj (mem 102 116) (conj (mem 116 27) lim)
def cofinal := all 102 (imp (mem 102 27) (ex 116 higher))
def hierarchy := all 116 (imp (mem 116 27) (ex 117 (layer 116 117)))
def eventuallyAbove := all 116 (all i (imp Cross.later (mem 27 i)))
def threshold := ex 102 (conj (mem 102 27) eventuallyAbove)
def condition := conj (layer 116 117) (conj lim (conj sampleData (mem 27 i)))
def sampleSlots := [116,117,118,i,Height.B]
def raised := Height.block sampleSlots condition
def sampling := all 116 (all 117 (imp (layer 116 117) samples))

private def atLimit : Rule eventuallyAbove (imp higher (imp (layer 116 117)
    (imp samples raised))) := by
  let Γ := [sampleData,layer 116 117,higher,eventuallyAbove]
  have h : Seq Γ eventuallyAbove := Seq.top.weak.weak.weak
  have d : Seq Γ higher := Seq.top.weak.weak
  have l : Seq Γ (layer 116 117) := Seq.top.weak
  have s : Seq Γ sampleData := Seq.top
  have c := h.spec.spec.mp (Seq.pair d.first (Seq.pair d.second.first s.second.first))
  have u : Seq Γ condition := Seq.pair l (Seq.pair d.second.second (Seq.pair s c))
  have r : Seq Γ raised := Seq.witness 116 (Seq.witness 117 (Seq.witness 118
    (Seq.witness i (Seq.witness Height.B u))))
  exact (Height.unpack [118,i,Height.B] r (by decide +kernel)).intro.intro.intro.intro.proof

private def next : Rule sampling (imp hierarchy (imp cofinal (imp threshold raised))) := by
  let u := conj (mem 102 27) eventuallyAbove
  let Γ := [u,cofinal,hierarchy,sampling]
  have e : Seq Γ u := Seq.top
  have c : Seq Γ cofinal := Seq.top.weak
  have d : Seq Γ hierarchy := Seq.top.weak.weak
  have h : Seq Γ sampling := Seq.top.weak.weak.weak
  have w : Seq Γ raised := by
    apply Seq.obtainEx (c.spec.mp e.first) _ (LTF.U1.Junk.clearSlots (by decide)) (by decide +kernel)
    have b : Seq (higher::Γ) higher := Seq.top
    have z := ((Seq.mp.liftTree atLimit).mp e.second.weak).mp b
    apply Seq.obtainEx (d.spec.weak.mp b.second.first) _ (LTF.U1.Junk.clearSlots (by decide)) (by decide +kernel)
    exact (z.weak.mp Seq.top).mp (h.spec.spec.weak.weak.mp Seq.top)
  exact (Height.unpack [102] w (by decide +kernel)).intro.intro.intro.intro.proof

def raiseSegment : Rule opened (imp hierarchy (imp cofinal (imp threshold raised))) :=
  LTF.U1.cut sample next

end LTF.UG2.Column.Interpolation
