import LTF.UG3.Opening
import LTF.UG3.Separation
import LTF.C.OrdinalIndex

/-! Obtain the two images in samePiece from a single layer and a single
    column. The names of the original cut and its image remain available
    for the small-graph argument. -/
namespace LTF.UG3.Interpolation
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (F D gamma i)
open Descent (edge)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def indices := all 34 (imp (mem 34 gamma) (mem 34 D))

def onLevel : Rule Square.rankData indices := by
  have h : Seq [Square.rankData] (ex RankRule.H Square.readyRank) := ⟨Square.rankWitness⟩
  have v : Seq [Square.readyRank,Square.rankData] indices := by
    let Γ := [Square.readyRank,Square.rankData]
    have t : Seq Γ Square.readyRank := Seq.top
    have d : Seq Γ (imp ((OrdinalIndex.input.change 30 27).change 31 D) indices) :=
      ((Seq.mp.liftTree (.generalize 30 (.generalize 31 OrdinalIndex.derive))).inst 27
        (by decide)).inst D (by decide)
    exact d.mp (Seq.pair t.second (Seq.pair t.first.second.second.first
      (Seq.pair t.first.first t.first.second.first)))
  exact (Seq.obtainEx h v (fresh (by decide)) (by decide)).intro.proof

def below : Rule layered indices := LTF.U1.cut Square.fromLayered onLevel

private def slice := piece 115 117 118
private def rank := layer 116 117

private def separate : Tree (ex 118 slice) := by
  have h : Seq [] (ex 122 (piece 115 117 122)) :=
    (Seq.mp.liftTree (.generalize 121 Square.cutAt)).inst 117 (by decide)
  have s : Seq [] (ex 118 slice) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have t : Seq [piece 115 117 122] (piece 115 117 122) := Seq.top
    apply Seq.deny t.weak
    exact (Seq.top (p := all 118 (neg slice))).inst 122 (by decide)
  exact s.proof

private def small : Rule layered (imp rank (imp slice (mem 118 D))) := by
  let Γ := [slice,rank,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have a : Seq Γ (imp (pieceAt 115 117 118) (mem 118 D)) :=
    (((Seq.mp.liftTree Square.pieceMem).mp h).spec.inst 117 (by decide)).inst 118 (by decide)
  have v : Seq Γ (pieceAt 115 117 118) := by
    have t : Seq Γ (conj rank slice) := Seq.pair Seq.top.weak Seq.top
    apply Seq.deny t.weak
    exact (Seq.top (p := all 128 (neg (conj (layer 128 117) slice)))).inst 116 (by decide)
  exact (a.mp v).intro.intro.intro.proof

private def images := conj (edge F 116 i) (edge F 118 Height.B)
private def pair : Rule Square.onDomain (imp (conj (mem 116 D) (mem 118 D))
    (ex i (ex Height.B images))) := by
  let p := conj (mem 116 D) (mem 118 D)
  let Γ := [p,Square.onDomain]
  have t : Seq Γ Square.onDomain := Seq.top.weak
  have h : Seq Γ p := Seq.top
  have a : Seq Γ (imp (mem 116 D) (ex 123 (edge F 116 123))) := t.inst 116 (by decide)
  have b : Seq Γ (imp (mem 118 D) (ex 123 (edge F 118 123))) := t.inst 118 (by decide)
  have x : Seq Γ (ex i (edge F 116 i)) := Alpha.convert (a.mp h.first) (by decide)
  have y : Seq Γ (ex Height.B (edge F 118 Height.B)) := Alpha.convert (b.mp h.second) (by decide)
  have w : Seq Γ (ex i (ex Height.B images)) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness i (Seq.witness Height.B (Seq.pair Seq.top.weak Seq.top))
  exact w.intro.intro.proof

def sampleData := conj slice (conj images samePiece)
def samples := ex 118 (ex i (ex Height.B sampleData))

private def retain : Rule column (imp rank (imp slice (imp images samples))) := by
  let Γ := [images,slice,rank,column]
  have c : Seq Γ column := Seq.top.weak.weak.weak
  have d : Seq Γ rank := Seq.top.weak.weak
  have s : Seq Γ slice := Seq.top.weak
  have e : Seq Γ images := Seq.top
  have m : Seq Γ samePiece := Seq.witness 115 (Seq.witness 116 (Seq.witness 117 (Seq.witness 118
    (Seq.pair c.first (Seq.pair c.second.second (Seq.pair d (Seq.pair s e)))))))
  have z : Seq Γ samples := Seq.witness 118 (Seq.witness i
    (Seq.witness Height.B (Seq.pair s (Seq.pair e m))))
  exact z.intro.intro.intro.intro.proof

private def inputs := conj layered (conj Square.onDomain column)
private def atRank : Rule inputs (all 116 (all 117 (imp rank samples))) := by
  let Γ := [rank,inputs]
  have h : Seq Γ inputs := Seq.top.weak
  have r : Seq Γ rank := Seq.top
  have t : Seq Γ (imp (mem 116 gamma) (mem 116 D)) :=
    ((Seq.mp.liftTree below).mp h.first).inst 116 (by decide)
  have a := ((Seq.mp.liftTree small).mp h.first).mp r
  have z := ((Seq.mp.liftTree retain).mp h.second.second).mp r
  have u : Seq Γ samples := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide)) (by decide)
    have s : Seq (slice::Γ) slice := Seq.top
    have v := ((Seq.mp.liftTree pair).mp h.second.first.weak).mp
      (Seq.pair (t.mp r.first).weak (a.weak.mp s))
    apply Seq.obtainEx v _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact (z.weak.mp s).weak.weak.mp Seq.top
  exact (Seq.gen 116 (Seq.gen 117 u.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

def sample : Rule opened (all 116 (all 117 (imp (layer 116 117) samples))) := by
  have h : Seq [opened] opened := Seq.top
  have c := (Seq.mp.liftTree ticketCarrier).mp h.first
  have a : Seq [opened] layered := c.first.first.first.first
  have t : Seq [opened] Square.onDomain := h.second.second.first.second.second.second.second.second
  exact ((Seq.mp.liftTree atRank).mp (Seq.pair a (Seq.pair t h.second.second.second))).intro.proof

end LTF.UG3.Interpolation
