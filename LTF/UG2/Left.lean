import LTF.UG2.Common
import LTF.UG2.Pieces
import LTF.UG2.PieceBound
import LTF.UG2.UnitRead

/-! G17d. At every visible pair use a cut in the domain. A positive
entry of the unit trace supplies membership in that very cut. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered layer carrierData piece pieceAt acts query)
open Height (D inSquare tests cell)
open Descent (edge I)
open Relation (fresh)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Left

def segment := conj (pieceAt 41 121 122) (conj (inSquare 121) (mem 122 D))
def available := ex 121 (ex 122 segment)

private def realize : Seq [piece 41 121 122,Common.joint,layered] available := by
  let Γ := [piece 41 121 122,Common.joint,layered]
  have p : Seq Γ (piece 41 121 122) := Seq.top
  have c : Seq Γ Common.joint := Seq.top.weak
  have h : Seq Γ layered := Seq.top.weak.weak
  have e : Seq Γ (pieceAt 41 121 122) := by
    apply Seq.obtainEx c.first _ (fresh (by decide)) (by decide)
    exact Seq.witness 128 (Seq.pair Seq.top p.weak)
  have b := ((Seq.mp.liftTree Square.pieceMem).mp h).spec.spec.mp (Seq.pair c.second.first p)
  exact Seq.witness 121 (Seq.witness 122 (Seq.pair e (Seq.pair c.second.second b)))

def segments : Rule layered (tests D available) := by
  have h : Seq [layered] (tests D (ex 121 Common.joint)) := ⟨Common.common⟩
  have d : Seq [Common.joint,layered] available :=
    Seq.obtainEx (Seq.mp.liftTree Pieces.make) realize (fresh (by decide)) (by decide)
  have u : Seq [inSquare D,layered] available := by
    apply Seq.obtainEx (h.spec.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact d.intro.weak.weak.mp Seq.top
  exact (Seq.gen 15 (Seq.gen 16 u.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def reading := all 122 (all 123 (iff (edge I 122 123)
  (conj (conj (mem 122 D) (mem 123 D)) (mem 123 122))))
private def visible := all 123 (imp (Lift.ordered 123 15 16) (mem 123 D))
private def hit := conj (pieceAt 41 121 122) (conj (inSquare 121)
  (conj (Lift.ordered 123 15 16) (edge I 122 123)))

private def cutLaw : Rule (pieceAt 41 121 122) (imp (inSquare D)
    (iff (cell 122) (conj (inSquare 121) (cell 41)))) := by
  let p := pieceAt 41 121 122
  let q := conj (layer 128 121) (piece 41 121 122)
  have h : Seq [p] (ex 128 q) := Seq.top
  have d : Seq [q,p] q := Seq.top
  exact (Seq.obtainEx h d.second.second.spec.spec (fresh (by decide)) (by decide)).intro.proof

private def base := conj (inSquare D) reading

private def read : Rule base (imp (query I 41) (cell 41)) := by
  let Γ := [hit,base]
  have a : Seq Γ hit := Seq.top
  have b : Seq Γ base := Seq.top.weak
  have t := (b.second.spec.spec.first.mp a.second.second.second).second
  have k : Seq Γ (cell 122) := by
    let n := all 7 (neg (conj (mem 7 122) (Height.pairAt 7)))
    have u : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair t a.second.second.first).weak (u.inst 123 (by decide))
  have d := ((((Seq.mp.liftTree cutLaw).mp a.first).mp b.first).first.mp k).second
  exact (Height.unpack [121,122,123] d (by decide)).intro.intro.proof

private def answer : Rule base (imp visible (imp (cell 41) (imp available (query I 41)))) := by
  let Γ := [segment,cell 41,visible,base]
  have m : Seq Γ segment := Seq.top
  have u : Seq Γ visible := Seq.top.weak.weak
  have b : Seq Γ base := Seq.top.weak.weak.weak
  have h := (((Seq.mp.liftTree cutLaw).mp m.first).mp b.first).second.mp
    (Seq.pair m.second.first Seq.top.weak)
  let p := conj (mem 123 122) (Lift.ordered 123 15 16)
  have d : Seq Γ (ex 123 p) := Alpha.convert h (by decide)
  have z : Seq Γ (query I 41) := by
    apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
    have r : Seq (p::Γ) p := Seq.top
    have v := u.spec.weak.mp r.second
    have e := b.second.spec.spec.second.weak.mp (Seq.pair (Seq.pair m.second.second.weak v) r.first)
    exact Seq.witness 121 (Seq.witness 122 (Seq.witness 123 (Seq.pair m.first.weak
      (Seq.pair m.second.first.weak (Seq.pair r.second e)))))
  exact (Height.unpack [121,122] z (by decide)).intro.intro.intro.intro.proof

def allCells : Rule carrierData (tests D (iff (cell 41) (query I 41))) := by
  let Γ := [inSquare D,carrierData]
  have d : Seq Γ carrierData := Seq.top.weak
  have h : Seq Γ layered := d.first.first.first.first
  have b : Seq Γ base := Seq.pair Seq.top ((Seq.mp.liftTree unitRead).mp d)
  have v := ((Seq.mp.liftTree Square.orderedMem).mp h).spec.spec.mp Seq.top
  have s := ((Seq.mp.liftTree segments).mp h).spec.spec.mp Seq.top
  have u := ((Seq.mp.liftTree answer).mp b).mp v
  have r := Seq.pair (Seq.intro ((u.weak.mp Seq.top).mp s.weak)) ((Seq.mp.liftTree read).mp b)
  exact (Seq.gen 15 (Seq.gen 16 r.intro (fresh (by decide))) (fresh (by decide))).intro.proof

end Left

def leftUnit : Rule carrierData (all 41 (imp (Stage.elt 41) (acts I 41 41))) := by
  let Γ := [Stage.elt 41,carrierData]
  have h : Seq Γ carrierData := Seq.top.weak
  have a : Seq Γ (iff (Stage.elt 41) (conj (Height.clean 41)
      (ex 111 (conj (mem 111 Height.pool) (Height.describes D 41 111))))) :=
    h.second.first.inst 41 (by decide)
  have z := Seq.pair (a.first.mp Seq.top).first ((Seq.mp.liftTree Left.allCells).mp h)
  exact (Seq.gen 41 z.intro (fresh (by decide))).intro.proof

end LTF.UG2
