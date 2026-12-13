import LTF.UG2.NestedLevels
import LTF.UG2.Separate
import LTF.UG2.Stable

/-! G14. Supply the graph of segment coordinates before a product is
known to be on the carrier. The stage and cut bounds are the UG3
arguments in LowerLevels and PieceBound. A coordinate can have many
cuts, so this graph is a relation throughout. -/
namespace LTF.UG2.Segments
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered layer pieceAt carrierData coords)
open Height (D segments)
open Descent (edge)
open Relation (fresh)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def coord (x s : Nat) := ex 126 (conj (pieceAt 41 126 s) (mem x 126))

private theorem slots : Relation.Slots coord := by
  constructor <;> first | rfl | decide

private def sep : Tree (ex 23 (Relation.separated coord)) := by
  let p := Separate.test (Relation.matrix coord 0) 62 23
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (iff (mem 16 23) (conj (mem 16 62) (Relation.matrix coord 16))) :=
    h.inst 16 (by decide)
  have d := (Seq.gen 16 t (fresh (by decide))).intro.proof
  exact (Stage.liftEx 23 d).mp (Separate.matrixSep coord (by decide))

private def witness : Rule (pieceAt 41 126 112) (ex 128 (layer 128 126)) :=
  Stage.liftEx 128 project

private def contained : Rule layered (all 110 (all 112 (imp (coord 110 112)
    (conj (mem 110 D) (mem 112 D))))) := by
  let Γ := [coord 110 112,layered]
  have h : Seq Γ layered := Seq.top.weak
  have p : Seq Γ (imp (pieceAt 41 126 112) (mem 112 D)) :=
    (((Seq.mp.liftTree NestedLevels.allPieces).mp h).spec.inst 126 (by decide)).inst 112
      (by decide)
  have q : Seq Γ (imp (ex 128 (layer 128 126)) (mem 126 D)) :=
    ((Seq.mp.liftTree NestedLevels.levelsInside).mp h).inst 126 (by decide)
  have t : Seq Γ (imp (mem 126 D) (all 41 (imp (mem 41 126) (mem 41 D)))) :=
    ((Seq.mp.liftTree Stable.domain).mp h).first.inst 126 (by decide)
  have d : Seq Γ (conj (mem 110 D) (mem 112 D)) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let a := conj (pieceAt 41 126 112) (mem 110 126)
    have w : Seq (a::Γ) a := Seq.top
    have y := q.weak.mp ((Seq.mp.liftTree witness).mp w.first)
    have z : Seq (a::Γ) (imp (mem 110 126) (mem 110 D)) :=
      (t.weak.mp y).inst 110 (by decide)
    exact Seq.pair (z.mp w.second) (p.weak.mp w.first)
  exact (Seq.gen 110 (Seq.gen 112 d.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def graph : Rule layered (ex 23 (Relation.exactGraph coord)) := by
  have r : Seq [] (imp (all 110 (all 112 (imp (coord 110 112)
      (conj (mem 110 D) (mem 112 D))))) (ex 23 (Relation.exactGraph coord))) :=
    (Seq.mp.liftTree (.generalize 60 (Relation.exactOnly slots sep))).inst D (by decide)
  exact cut contained r.proof

private def renameGraph : Rule (Relation.exactGraph coord) (ex segments (coords 41)) := by
  let p := Relation.exactGraph coord
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (iff (edge 23 124 125) (coord 124 125)) :=
    (h.inst 124 (by decide)).inst 125 (by decide)
  have q := Seq.gen 124 (Seq.gen 125 a (fresh (by decide))) (fresh (by decide))
  let n := all segments (neg (coords 41))
  have b : Seq [n,p] n := Seq.top
  exact (Seq.deny q.weak (b.inst 23 (by decide))).intro.proof

def build : Rule layered (ex segments (coords 41)) :=
  cut graph (forgetOne 23 (by decide) renameGraph)

def supply : Rule carrierData (all 41 (imp (Stage.elt 41) (ex segments (coords 41)))) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have u := (Seq.mp.liftTree build).mp h.first.first.first.first
  have a : Seq [carrierData] (imp (Stage.elt 41) (ex segments (coords 41))) :=
    Seq.intro u.weak
  exact (Seq.gen 41 a (fresh (by decide))).intro.proof

end LTF.UG2.Segments