import LTF.UG3.Pool
import LTF.UG3.Separation
import LTF.UG3.Cover

namespace LTF.UG3
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (tests D inSquare segments F)
open Descent (edge I)
set_option maxRecDepth 8192

namespace Square

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def witnessAt : Rule commonLayer (ex 122 (pieceAt 115 121 122)) := by
  have h : Seq [commonLayer] commonLayer := Seq.top
  have s : Seq [commonLayer] (ex 122 (piece 115 121 122)) := Seq.mp.liftTree cutAt
  have a : Seq [commonLayer] (ex 122 (pieceAt 115 121 122)) := by
    apply Seq.obtainEx s _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx h.first.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 122 (Seq.witness 128 (Seq.pair Seq.top Seq.top.weak))
  exact a.intro.proof

private def linked (u : Nat) := ex 126 (conj (pieceAt 115 126 122) (mem u 126))
private def coordPair := conj (edge segments 15 122) (edge segments 16 122)
private def link : Rule (coords 115) (imp (inSquare 121) (imp (pieceAt 115 121 122) coordPair)) := by
  let Γ := [pieceAt 115 121 122,inSquare 121,coords 115]
  have h : Seq Γ (coords 115) := Seq.top.weak.weak
  have k : Seq Γ (inSquare 121) := Seq.top.weak
  have l : Seq Γ (iff (edge segments 15 122) (linked 15)) :=
    (h.inst 15 (by decide)).inst 122 (by decide)
  have r : Seq Γ (iff (edge segments 16 122) (linked 16)) :=
    (h.inst 16 (by decide)).inst 122 (by decide)
  have a : Seq Γ (linked 15) := by
    let n := all 126 (neg (conj (pieceAt 115 126 122) (mem 15 126)))
    have u : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair (Seq.top : Seq Γ (pieceAt 115 121 122)) k.first).weak
      (u.inst 121 (by decide))
  have b : Seq Γ (linked 16) := by
    let n := all 126 (neg (conj (pieceAt 115 126 122) (mem 16 126)))
    have u : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair (Seq.top : Seq Γ (pieceAt 115 121 122)) k.second).weak
      (u.inst 121 (by decide))
  exact (Seq.pair (l.second.mp a) (r.second.mp b)).intro.intro.intro.proof

private def chosen := ex 17 (ex 18 Height.available)
private def small := all 115 (all 121 (all 122
    (imp (pieceAt 115 121 122) (mem 122 D))))

private def takeImage : Rule small (imp onDomain (imp (coords 115)
    (imp commonLayer chosen))) := by
  let Γ := [commonLayer,coords 115,onDomain,small]
  have h : Seq Γ commonLayer := Seq.top
  have c : Seq Γ (coords 115) := Seq.top.weak
  have e : Seq Γ onDomain := Seq.top.weak.weak
  have b : Seq Γ small := Seq.top.weak.weak.weak
  have z := (Seq.mp.liftTree witnessAt).mp h
  have d : Seq Γ (ex 122 (ex 123 (conj coordPair (edge F 122 123)))) := by
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    have w : Seq (pieceAt 115 121 122::Γ) (pieceAt 115 121 122) := Seq.top
    have y := (((Seq.mp.liftTree link).mp c.weak).mp h.second.weak).mp w
    have t := e.spec.weak.mp (b.spec.spec.spec.weak.mp w)
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    exact Seq.witness 122 (Seq.witness 123 (Seq.pair y.weak Seq.top))
  have u : Seq Γ chosen := Alpha.convert d (by decide)
  exact u.intro.intro.intro.intro.proof

private def covered : Rule small (imp onDomain (imp (coords 115)
    (imp (tests D (ex 121 commonLayer)) Height.filled))) := by
  let Γ := [inSquare D,tests D (ex 121 commonLayer),coords 115,onDomain,small]
  have c : Seq Γ (coords 115) := Seq.top.weak.weak
  have e : Seq Γ onDomain := Seq.top.weak.weak.weak
  have b : Seq Γ small := Seq.top.weak.weak.weak.weak
  have j : Seq Γ (tests D (ex 121 commonLayer)) := Seq.top.weak
  have w := (((Seq.mp.liftTree takeImage).mp b).mp e).mp c
  have d := Seq.obtainEx (j.spec.spec.mp Seq.top) (w.weak.mp Seq.top)
    (fresh (by decide)) (by decide)
  have r := Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide))) (fresh (by decide))
  exact r.intro.intro.intro.intro.proof

private def participant := conj (Stage.elt 115) (conj (Stage.column 115) (coords 115))

def useTicket : Rule small (imp onDomain (imp (ex 115 participant)
    (imp (tests D (ex 121 commonLayer)) Height.filled))) := by
  let Γ := [tests D (ex 121 commonLayer),ex 115 participant,onDomain,small]
  have a : Seq Γ (ex 115 participant) := Seq.top.weak
  have e : Seq Γ onDomain := Seq.top.weak.weak
  have b : Seq Γ small := Seq.top.weak.weak.weak
  have d : Seq Γ Height.filled := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    have h : Seq (participant::Γ) participant := Seq.top
    exact ((((Seq.mp.liftTree covered).mp b.weak).mp e.weak).mp h.second.second).mp Seq.top.weak
  exact d.intro.intro.intro.intro.proof

end Square

/-- G25. The two external unit rules are used to find a common
level. Each query then uses a single cut of the ticket's column,
with an image in the representative from the interpolation data. -/
def fill (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule interpolationBody Height.filled := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have d := h.first.first
  have c : Seq [interpolationBody] carrierData := d.first.first
  have l : Seq [interpolationBody] layered := c.first.first.first.first
  have a := (Seq.mp.liftTree Square.pieceMem).mp l
  have f := (Seq.mp.liftTree Square.totalF).mp
    (Seq.pair c.first.second h.second.second.first.first)
  have k := (Seq.mp.liftTree (Square.jointly unit units)).mp d
  have u := (((Seq.mp.liftTree Square.useTicket).mp a).mp f).mp h.first.second
  exact (u.mp k).intro.proof

end LTF.UG3
