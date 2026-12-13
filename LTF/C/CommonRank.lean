import LTF.Integration.FixedTape
import LTF.C.ColumnProof
import LTF.C.SegmentRange

/-! Relate the rank-indexed product to the fixed segment relation.
Two coordinate edges may use different ranks. Keeping the same segment
object, take the larger of the two levels before reading a cell. -/
namespace LTF.C.Hilbert.CommonRank
open LTF Formula
open Descent (edge)
open Height (segments D inSquare)
open Stage (elt mul)

set_option maxRecDepth 8192

/-- A cut of y on the square of a rank level below gamma.
All tests on the resulting graph use the same set S. -/
def piece (y v s : Nat) := conj (Height.clean s)
  (Height.tests D (iff (Height.cell s)
    (conj (Height.inSquare v) (Height.cell y))))
def layer (a v : Fin 140) := conj (mem a.val 27)
  (OpenB.read (B.EmbeddingFormula.rankStage a v))
def pieceAt (y : Nat) (v : Fin 140) (s : Nat) := ex 128 (conj (layer 128 v) (piece y v.val s))
def query (x y : Nat) := ex 121 (ex 122 (ex 123
  (conj (pieceAt y 121 122) (conj (Height.inSquare 121)
    (conj (Lift.ordered 123 15 16) (edge x 122 123))))))
def acts (x y z : Nat) := conj (Height.clean z)
  (Height.tests D (iff (Height.cell z) (query x y)))
def law := all 110 (all 111 (imp (conj (elt 110) (elt 111))
  (all 112 (iff (mul 110 111 112) (acts 110 111 112)))))
def coords (y : Nat) := all 124 (all 125 (iff (edge segments 124 125)
  (ex 126 (conj (pieceAt y 126 125) (mem 124 126)))))

def side (x : Nat) (v : Fin 140) := conj (pieceAt 115 v 17) (mem x v.val)
def together (v : Fin 140) := conj (pieceAt 115 v 17) (inSquare v.val)
def joint := ex 126 (together 126)
def level (v : Fin 140) := ex 128 (layer 128 v)
def chain := all 15 (all 16 (all 126 (all 127 (imp (level 126) (imp (level 127)
  (imp (mem 15 126) (imp (mem 16 127) (imp (neg (mem 16 126)) (mem 15 127)))))))))
def below := all 126 (imp (level 126) (mem 126 D))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def readX : Tree (imp (coords 115) (iff (edge segments 15 17) (ex 126 (side 15 126)))) := by
  have h : Seq [coords 115] (coords 115) := Seq.top
  have v : Seq [coords 115] (iff (edge segments 15 17) (ex 126 (side 15 126))) :=
    (h.inst 15 (by decide +kernel)).inst 17 (by decide +kernel)
  exact v.intro.proof

private def readY : Tree (imp (coords 115) (iff (edge segments 16 17) (ex 126 (side 16 126)))) := by
  have h : Seq [coords 115] (coords 115) := Seq.top
  have v : Seq [coords 115] (iff (edge segments 16 17) (ex 126 (side 16 126))) :=
    (h.inst 16 (by decide +kernel)).inst 17 (by decide +kernel)
  exact v.intro.proof

private def renameSecond : Tree (imp (ex 126 (side 16 126)) (ex 127 (side 16 127))) := by
  let Γ := [all 127 (neg (side 16 127)),ex 126 (side 16 126)]
  have n : Seq Γ (all 127 (neg (side 16 127))) := Seq.top
  have s : Seq Γ (neg (side 16 126)) := n.inst 126 (by decide +kernel)
  have r := Seq.gen 126 s (fresh (by decide +kernel))
  exact (Seq.deny r Seq.top.weak).intro.proof

private def atLevel (v : Fin 140) : Tree (imp (pieceAt 115 v 17) (level v)) :=
  Stage.liftEx 128 (Seq.top (Γ := []) (p := conj (layer 128 v) (piece 115 v.val 17))).first.intro.proof

private def combine : Tree (imp chain (imp (side 15 126) (imp (side 16 127) joint))) := by
  let Γ := [all 126 (neg (together 126)),side 16 127,side 15 126,chain]
  have n : Seq Γ (all 126 (neg (together 126))) := Seq.top
  have y : Seq Γ (side 16 127) := Seq.top.weak
  have x : Seq Γ (side 15 126) := Seq.top.weak.weak
  have t : Seq Γ chain := Seq.top.weak.weak.weak
  have a := (Seq.mp.liftTree (atLevel 126)).mp x.first
  have b := (Seq.mp.liftTree (atLevel 127)).mp y.first
  have outside : Seq Γ (neg (mem 16 126)) :=
    Seq.deny (Seq.pair x.first.weak (Seq.pair x.second.weak Seq.top)) n.spec.weak
  have inside := ((((t.spec.spec.spec.spec.mp a).mp b).mp x.second).mp y.second).mp outside
  have k : Seq Γ (neg (together 127)) := n.inst 127 (by decide +kernel)
  have j : Seq Γ (together 127) := Seq.pair y.first (Seq.pair inside y.second)
  exact (Seq.deny j k).intro.intro.intro.proof

def derive : Tree (imp (coords 115) (imp chain (iff HeightFibres.common joint))) := by
  let Γ := [chain,coords 115]
  have c : Seq Γ (coords 115) := Seq.top.weak
  have h : Seq Γ chain := Seq.top
  have a := (Seq.mp.liftTree readX).mp c
  have b := (Seq.mp.liftTree readY).mp c
  have f : Seq (HeightFibres.common::Γ) joint := by
    have w : Seq (HeightFibres.common::Γ) HeightFibres.common := Seq.top
    have x := a.first.weak.mp w.first
    have y := (Seq.mp.liftTree renameSecond).mp (b.first.weak.mp w.second)
    have d := (Seq.mp.liftTree combine).mp h
    apply Seq.obtainEx x _ (fresh (by decide +kernel)) (by decide +kernel)
    have u : Seq (side 15 126::HeightFibres.common::Γ) (side 15 126) := Seq.top
    exact Seq.obtainEx y.weak ((d.weak.weak.mp u).weak.mp Seq.top)
      (fresh (by decide +kernel)) (by decide +kernel)
  have r : Seq (joint::Γ) HeightFibres.common := by
    have v : Seq (joint::Γ) joint := Seq.top
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide)
    have w : Seq (together 126::joint::Γ) (together 126) := Seq.top
    exact Seq.pair (a.second.weak.weak.mp (Seq.witness 126 (Seq.pair w.first w.second.first)))
      (b.second.weak.weak.mp (Seq.witness 126 (Seq.pair w.first w.second.second)))
  exact (Seq.pair f.intro r.intro).intro.intro.proof

end LTF.C.Hilbert.CommonRank
