import LTF.UG2.Joint
import LTF.UG2.Relation

/-! Compare the two existential readings of a single cell. The pair is
in the image of the cut. Neither of its coordinates has to be an image.
Different cuts that register the same piece can be joined. -/
namespace LTF.UG2.Query
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D F inSquare tests cell lookup describes available)
open Descent (edge)
open Relation (fresh)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def ordered := Lift.ordered 123 15 16
private def pieceData := conj (pieceAt 41 121 122) (inSquare 121)
private def hit := conj (pieceAt 41 121 122)
  (conj (inSquare 121) (conj ordered (edge 3 122 123)))
private def image := conj (edge F 122 18) (mem 123 18)
private def reached := conj (conj (edge Height.segments 15 122)
  (edge Height.segments 16 122)) (edge F 122 18)
private def outcome := conj reached (cell 18)
private def places := all 122 (iff (conj (edge Height.segments 15 122)
    (edge Height.segments 16 122)) (ex 121 pieceData))
private def info := conj places (all 121 (all 122 (all 123 (conj
  (imp (pieceAt 41 121 122) (mem 122 D))
  (conj (imp ordered (mem 123 D)) (imp (conj (mem 122 D) (mem 123 D))
    (iff (edge 3 122 123) (ex 18 image))))))))

private def decode : Rule info (imp (query 3 41) lookup) := by
  have d : Seq [image,hit,info] info := Seq.top.weak.weak
  have a : Seq [image,hit,info] hit := Seq.top.weak
  have b : Seq [image,hit,info] image := Seq.top
  have c := d.first.spec.second.mp (Seq.witness 121 (Seq.pair a.first a.second.first))
  have p : Seq [image,hit,info] (cell 18) := by
    let n := all 7 (neg (conj (mem 7 18) (Height.pairAt 7)))
    have m : Seq [n,image,hit,info] n := Seq.top
    exact Seq.deny (Seq.pair b.second a.second.second.first).weak (m.inst 123 (by decide))
  have w : Seq [image,hit,info] lookup := by
    have l := Seq.witness 122 (Seq.witness 18 (Seq.pair (Seq.pair c b.first) p))
    exact Alpha.convert l (by decide)
  have t : Seq [hit,info] info := Seq.top.weak
  have u : Seq [hit,info] hit := Seq.top
  have v := t.second.spec.spec.spec.second.second.mp (Seq.pair (t.second.spec.spec.spec.first.mp u.first)
    (t.second.spec.spec.spec.second.first.mp u.second.second.first))
  have r := Seq.obtainEx (v.first.mp u.second.second.second) w (fresh (by decide)) (by decide)
  exact (Height.unpack [121,122,123] r (by decide)).intro.intro.proof

private def encode : Rule info (imp lookup (query 3 41)) := by
  let pair := conj (mem 123 18) ordered
  let Γ := [pair,pieceData,outcome,info]
  have d : Seq Γ info := Seq.top.weak.weak.weak
  have a : Seq Γ pieceData := Seq.top.weak
  have b : Seq Γ outcome := Seq.top.weak.weak
  have c : Seq Γ pair := Seq.top
  have v := d.second.spec.spec.spec.second.second.mp (Seq.pair (d.second.spec.spec.spec.first.mp a.first)
    (d.second.spec.spec.spec.second.first.mp c.second))
  have e := v.second.mp (Seq.witness 18 (Seq.pair b.first.second c.first))
  have w : Seq Γ hit := Seq.pair a.first (Seq.pair a.second (Seq.pair c.second e))
  have z : Seq Γ (query 3 41) := Seq.witness 121 (Seq.witness 122 (Seq.witness 123 w))
  have t : Seq [outcome,info] outcome := Seq.top
  have s : Seq [outcome,info] info := Seq.top.weak
  have p : Seq [outcome,info] (ex 123 pair) := Alpha.convert t.second (by decide)
  have r := Seq.obtainEx p.weak z (fresh (by decide)) (by decide)
  have k := Seq.obtainEx (s.first.spec.first.mp t.first.first) r (fresh (by decide)) (by decide)
  have y : Seq [lookup,info] (ex 122 (ex 18 outcome)) :=
    Alpha.convert (Seq.top : Seq [lookup,info] lookup) (by decide)
  exact ((Height.unpack [122,18] k (by decide)).intro.weak.mp y).intro.intro.proof

private def joins := all 17 (tests D (iff Joint.registered Joint.common))
private def small := all 41 (all 121 (all 122 (imp (pieceAt 41 121 122) (mem 122 D))))
private def pairs := tests D (all 123 (imp ordered (mem 123 D)))
private def facts := conj joins (conj small (conj pairs (describes D 3 F)))

private def point : Seq [inSquare D,facts] info := by
  let Γ := [inSquare D,facts]
  have t : Seq Γ facts := Seq.top.weak
  have a : Seq Γ (tests D (iff (conj (edge Height.segments 15 122)
      (edge Height.segments 16 122)) (ex 121 pieceData))) := t.first.inst 122 (by decide)
  have y := Seq.gen 122 (a.spec.spec.mp Seq.top) (fresh (by decide))
  have u := t.second.first.spec.spec.spec
  have z := (t.second.second.first.spec.spec.mp Seq.top).spec
  have d : Seq Γ (imp (conj (mem 122 D) (mem 123 D))
      (iff (edge 3 122 123) (ex 18 image))) :=
    (t.second.second.second.inst 122 (by decide)).inst 123 (by decide)
  have b := Seq.gen 123 (Seq.pair u (Seq.pair z d)) (fresh (by decide))
  exact Seq.pair y (Seq.gen 121 (Seq.gen 122 b (fresh (by decide))) (fresh (by decide)))

def reduce : Rule facts (tests D (iff (query 3 41) lookup)) := by
  have x := Seq.pair ((Seq.mp.liftTree decode).mp point) ((Seq.mp.liftTree encode).mp point)
  exact (Seq.gen 15 (Seq.gen 16 x.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def compare : Rule (conj layered (conj (coords 41) (describes D 3 F)))
    (tests D (iff (query 3 41) lookup)) := by
  let premise := conj layered (conj (coords 41) (describes D 3 F))
  have t : Seq [premise] premise := Seq.top
  have u := ((Seq.mp.liftTree Joint.same).mp t.first).mp t.second.first
  have a : Seq [premise] joins := Seq.gen 17 u (fresh (by decide))
  have b : Seq [premise] small := (Seq.mp.liftTree NestedLevels.allPieces).mp t.first
  have c : Seq [premise] pairs := (Seq.mp.liftTree Square.orderedMem).mp t.first
  exact ((Seq.mp.liftTree reduce).mp (Seq.pair a
    (Seq.pair b (Seq.pair c t.second.second)))).intro.proof

end LTF.UG2.Query
