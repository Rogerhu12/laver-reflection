import LTF.UG2.RelativeTests
import LTF.UG2.RankGrowth

/-! The two remaining guards use the structure's closure under pairs
and under subsets of an element. -/
namespace LTF.UG2.RelativeGrowth
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Height (inSquare)
open Relation (fresh)
open RelativeCell (good here triangle reads atEntry allEntries down trans)
open TransferCell (admissible)
open Relativize (boundedTwo bounded ident together)

set_option maxRecDepth 8192

def base := triangle 81 86 85

private def inside : Rule base (reads 101 (TransferCell.inside 81 86)) := by
  have h : Seq [base] base := Seq.top
  have d : Seq [base] (down 81 84) :=
    Seq.mp.liftTree ((trans.inst 81 (by decide +kernel)).inst 84 (by decide +kernel)).proof
  have a := ((d.mp h.first).mp h.second.first).weak.mp Seq.top
  exact (bounded 84 (fresh (by decide +kernel)) a (ident _) (ident (mem 84 86))).intro.proof

private def expands : Rule base (reads 101 (TransferCell.expands 81 85)) := by
  have h : Seq [base] base := Seq.top
  have d : Seq [base] (down 81 87) :=
    Seq.mp.liftTree ((trans.inst 81 (by decide +kernel)).inst 87 (by decide +kernel)).proof
  have a := ((d.mp h.first).mp h.second.first).weak.mp Seq.top
  have e : Seq [base] (atEntry 85 81 87) := Seq.mp.liftTree
    (((allEntries.inst 85 (by decide +kernel)).inst 81 (by decide +kernel)).inst 87 (by decide +kernel)).proof
  have k := e.weak.mp (Seq.pair h.first.weak (Seq.pair h.second.second.second.weak
    (Seq.pair h.second.first.weak a)))
  exact (bounded 87 (fresh (by decide +kernel)) a (ident _) k).intro.proof

private def fits : Rule base (reads 101 (TransferCell.fits 81 86)) := by
  let Γ := [inSquare 81,base]
  have h : Seq Γ base := Seq.top.weak
  have a := ((Seq.mp.liftTree RelativeCell.square).mp (Seq.pair h.first h.second.first)).mp Seq.top
  have w : Seq (RelativeCell.pair 79::Γ) (here 79) :=
    (h.first.second.first.spec.spec.mp a).spec.weak.mp Seq.top
  have b : Seq (here 79::Γ) (reads 101 (RelativeCell.pair 79)) :=
    (Seq.mp.liftTree RelativeCell.ordered).mp (Seq.pair h.first.first.weak (Seq.pair Seq.top a.weak))
  have z := bounded 79 (fresh (by decide +kernel)) w b (ident (mem 79 86))
  exact (boundedTwo 15 16 (fresh (by decide +kernel)) (fresh (by decide +kernel))
    a.first a.second (by decide +kernel) z).intro.proof

private def guard : Rule base (reads 101 (admissible 81 86 85)) := by
  have h : Seq [base] base := Seq.top
  have d := together ((Seq.mp.liftTree fits).mp h) ((Seq.mp.liftTree expands).mp h)
  have t := together ((Seq.mp.liftTree inside).mp h) d
  exact (together (ident (mem 81 86)) t).intro.proof

def data := conj (good 101) (conj (here 86) (here 85))

def preserves : Rule data (reads 101 (TransferCell.preserves 86 85)) := by
  have h : Seq [data] data := Seq.top
  have d : Seq [data] (down 86 81) :=
    Seq.mp.liftTree ((trans.inst 86 (by decide +kernel)).inst 81 (by decide +kernel)).proof
  let Γ := [admissible 81 86 85,data]
  have a : Seq Γ (here 81) := ((d.mp h.first).mp h.second.first).weak.mp Seq.top.first
  have b : Seq [here 81,data] base := Seq.pair h.first.weak (Seq.pair Seq.top h.second.weak)
  have e : Seq Γ base := Seq.pair h.first.weak (Seq.pair a h.second.weak)
  exact (bounded 81 (fresh (by decide +kernel)) a ((Seq.mp.liftTree guard).mp b)
    ((Seq.mp.liftTree RelativeTests.atLevel).mp e)).intro.proof

def state := conj (good 101) (conj (here 75) (here 81))

def cover : Rule state (reads 101 (RankGrowth.cover 75 81)) := by
  have h : Seq [state] state := Seq.top
  have d : Seq [state] (down 77 76) :=
    Seq.mp.liftTree ((trans.inst 77 (by decide +kernel)).inst 76 (by decide +kernel)).proof
  have t : Seq [mem 76 77,here 77,state] (here 76) :=
    ((d.weak.weak.mp h.first.weak.weak).mp Seq.top.weak).mp Seq.top
  have b := bounded 76 (fresh (by decide +kernel)) t (ident _) (ident (mem 76 75))
  have s := (h.first.second.second.spec.mp h.second.first).spec
  exact (bounded 77 (fresh (by decide +kernel)) (s.weak.mp Seq.top) b (ident (mem 77 81))).intro.proof

end LTF.UG2.RelativeGrowth
