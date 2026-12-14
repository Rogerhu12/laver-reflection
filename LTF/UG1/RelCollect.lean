import LTF.UG1.RelEvaluation

/-! Collect the graph of the one-step operation by Separation. The
finite family of truth equations is read off via pair injectivity. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace Truth

def keep (w : Nat) := ex 54 (ex 55 (conj (cell 30 w 54 55) (value 54 55)))
def lawAt (w : Nat) := iff (mem w 88) (conj (mem w 67) (keep w))
def law := all 0 (lawAt 0)

/- Keep the bound instance and its alpha certificate in independent
closed declarations so collection uses two named proof trees. -/
private def collectMatrix := keep 0
private def collectSeparationBody := ex collectMatrix.subset collectMatrix.defining
private def collectUniversal := all collectMatrix.domain collectSeparationBody

private def collectAxiom : Tree (closed collectUniversal) :=
  .leaf (.separation collectMatrix)

private def collectUnbound : Tree collectUniversal :=
  Tree.omitBind collectUniversal collectUniversal.bound collectAxiom

private theorem collectSafe :
    collectSeparationBody.allowed collectMatrix.domain 67 = true := by
  decide +kernel

private def collectInstance :
    Tree (collectSeparationBody.change collectMatrix.domain 67) :=
  (Seq.inst (Γ := []) (i := collectMatrix.domain) (p := collectSeparationBody)
    ⟨collectUnbound⟩ 67 collectSafe).proof

private def collectAtBound := ex collectMatrix.subset
  (all 0 (iff (mem 0 collectMatrix.subset) (conj (mem 0 67) collectMatrix)))

private theorem collectInstanceFormula :
    collectSeparationBody.change collectMatrix.domain 67 = collectAtBound := by
  decide +kernel

private def collectAtBoundProof : Tree collectAtBound :=
  Eq.mp (congrArg Tree collectInstanceFormula) collectInstance

private def collectAlphaBound := max collectAtBound.bound (ex 88 law).bound

private theorem collectAlphaLeft : collectAtBound.bound ≤ collectAlphaBound :=
  Nat.le_max_left _ _

private theorem collectAlphaRight : (ex 88 law).bound ≤ collectAlphaBound :=
  Nat.le_max_right _ _

private theorem collectAlphaNorm :
    FastAlpha.norm collectAlphaBound id collectAtBound =
      FastAlpha.norm collectAlphaBound id (ex 88 law) := by
  decide +kernel

private theorem collectAlphaAgrees :
    FastAlpha.agrees collectAlphaBound collectAtBound (ex 88 law) :=
  ⟨collectAlphaLeft,collectAlphaRight,collectAlphaNorm⟩

private def collectRename : Tree (imp collectAtBound (ex 88 law)) :=
  FastAlpha.convert collectAlphaBound collectAtBound (ex 88 law) collectAlphaAgrees

def collect : Tree (ex 88 law) :=
  Tree.mp collectRename collectAtBoundProof

def cleanResult : Rule law (clean 88) := by
  let Γ := [mem 0 88,law]
  have h : Seq Γ law := Seq.top.weak
  have k := (h.spec.first.mp Seq.top).second
  let p := conj (cell 30 0 54 55) (value 54 55)
  have z : Seq Γ (carrier 30 0) := by
    apply Seq.obtainEx k _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have a : Seq (p::ex 55 p::Γ) p := Seq.top
    exact Seq.witness 54 (Seq.witness 55 a.first)
  exact (Seq.gen 0 z.intro (clearSlots (by decide +kernel))).intro.proof

private def checkValue : Rule law (imp (query 88 56 47) (value 56 47)) := by
  let Γ := [query 88 56 47,law]
  have h : Seq Γ law := Seq.top.weak
  have d : Seq Γ (lawAt 16) := h.inst 16 (by decide +kernel)
  have u : Seq Γ (imp (op 16 54 55) (imp (op 16 56 47)
      (conj (eq 54 56) (eq 55 47)))) :=
    (((((Seq.mp.liftTree inject).inst 16 (by decide +kernel)).inst 54 (by decide +kernel)).inst 55
      (by decide +kernel)).inst 56 (by decide +kernel)).inst 47 (by decide +kernel)
  have z : Seq Γ (value 56 47) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let a := conj (mem 16 88) (op 16 56 47)
    have x : Seq (a::Γ) a := Seq.top
    apply Seq.obtainEx (d.first.weak.mp x.first).second _
      (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := conj (cell 30 16 54 55) (value 54 55)
    have y : Seq (p::ex 55 p::a::Γ) p := Seq.top
    have e := (u.weak.weak.weak.mp y.first.second.second).mp x.second.weak.weak
    have t : Seq (p::ex 55 p::a::Γ) (value 56 55) := eqMove e.first y.second (by decide +kernel)
    exact eqMove e.second t (by decide +kernel)
  exact z.intro.intro.proof

def readAt : Rule (bounds 30 67) (imp law (imp (Tuple.maps 47 100 30) (imp (mem 56 101)
    (iff (query 88 56 47) (value 56 47))))) := by
  let Γ := [mem 56 101,Tuple.maps 47 100 30,law,bounds 30 67]
  have h : Seq Γ law := Seq.top.weak.weak
  have t : Seq Γ (Tuple.maps 47 100 30) := Seq.top.weak
  have m : Seq Γ (mem 56 101) := Seq.top
  have b : Seq Γ (bounds 30 67) := Seq.top.weak.weak.weak
  have f : Seq Γ (imp (carrier 30 16) (mem 16 67)) := b.inst 16 (by decide +kernel)
  have d : Seq Γ (lawAt 16) := h.inst 16 (by decide +kernel)
  have u : Seq Γ (ex 16 (op 16 56 47)) :=
    fastConvert (((Seq.mp.liftTree RelSyntax.pairExists).inst 56 (by decide +kernel)).inst 47 (by decide +kernel))
      (by decide +kernel)
  have z : Seq (value 56 47::Γ) (query 88 56 47) := by
    apply Seq.obtainEx u.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Δ := op 16 56 47::value 56 47::Γ
    have c : Seq Δ (cell 30 16 56 47) := Seq.pair m.weak.weak (Seq.pair t.weak.weak Seq.top)
    have a : Seq Δ (carrier 30 16) := fastConvert (Seq.witness 56 (Seq.witness 47 c)) (by decide +kernel)
    have v : Seq Δ (value 56 47) := Seq.top.weak
    have k : Seq Δ (keep 16) := fastAlign (Seq.witness 56 (Seq.witness 47 (Seq.pair c v)))
      (by decide +kernel)
    have l := d.second.weak.weak.mp (Seq.pair (f.weak.weak.mp a) k)
    exact Seq.witness 16 (Seq.pair l Seq.top)
  exact (Seq.pair ((Seq.mp.liftTree checkValue).mp h) z.intro).intro.intro.intro.intro.proof

end Truth
end LTF.UG1.Rel
