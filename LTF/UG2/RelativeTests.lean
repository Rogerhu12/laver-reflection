import LTF.UG2.RelativeCell

namespace LTF.UG2.RelativeTests
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Height (inSquare cell tests)
open Relation (fresh)
open RelativeCell (good here triangle reads atEntry allEntries atProbe allProbes)
open TransferCell (probe)
open Relativize (boundedTwo)

set_option maxRecDepth 8192

def same : Rule (triangle 81 82 83) (reads 101 (TransferCell.same 81 82 83)) := by
  let s := triangle 81 82 83
  let Γ := [inSquare 81,s]
  have h : Seq Γ s := Seq.top.weak
  have a := h
  have u := ((Seq.mp.liftTree RelativeCell.square).mp (Seq.pair a.first a.second.first)).mp Seq.top
  have l : Seq Γ (atEntry 82 15 16) :=
    Seq.mp.liftTree (allEntries.inst 82 (by decide +kernel)).spec.spec.proof
  have lv := l.mp (Seq.pair a.first (Seq.pair a.second.second.first u))
  have r : Seq Γ (atEntry 83 15 16) :=
    Seq.mp.liftTree (allEntries.inst 83 (by decide +kernel)).spec.spec.proof
  have rv := r.mp (Seq.pair a.first (Seq.pair a.second.second.second u))
  exact (boundedTwo 15 16 (fresh (by decide +kernel)) (fresh (by decide +kernel))
    u.first u.second (by decide +kernel) (Relativize.equiv lv rv)).intro.proof

def read : Rule (conj (triangle 81 82 83) (here 85)) (reads 101 (TransferCell.reads 81 82 83 85)) := by
  let s := conj (triangle 81 82 83) (here 85)
  let Γ := [inSquare 81,s]
  have h : Seq Γ s := Seq.top.weak
  have a := h.first
  have u := ((Seq.mp.liftTree RelativeCell.square).mp (Seq.pair a.first a.second.first)).mp Seq.top
  have l : Seq Γ (atEntry 82 15 16) :=
    Seq.mp.liftTree (allEntries.inst 82 (by decide +kernel)).spec.spec.proof
  have lv := l.mp (Seq.pair a.first (Seq.pair a.second.second.first u))
  have r : Seq Γ (atProbe 83 85) :=
    Seq.mp.liftTree ((allProbes.inst 83 (by decide +kernel)).inst 85 (by decide +kernel)).proof
  have rv := r.mp (Seq.pair (Seq.pair a.first (Seq.pair a.second.second.second u)) h.second)
  exact (boundedTwo 15 16 (fresh (by decide +kernel)) (fresh (by decide +kernel))
    u.first u.second (by decide +kernel) (Relativize.equiv lv rv)).intro.proof

def probeIff : Rule (conj (triangle 81 82 83) (here 85)) (reads 101 (tests 81 (iff (probe 85 82) (probe 85 83)))) := by
  let s := conj (triangle 81 82 83) (here 85)
  let Γ := [inSquare 81,s]
  have h : Seq Γ s := Seq.top.weak
  have a := h.first
  have u := ((Seq.mp.liftTree RelativeCell.square).mp (Seq.pair a.first a.second.first)).mp Seq.top
  have l : Seq Γ (atProbe 85 82) :=
    Seq.mp.liftTree ((allProbes.inst 85 (by decide +kernel)).inst 82 (by decide +kernel)).proof
  have lv := l.mp (Seq.pair (Seq.pair a.first (Seq.pair h.second u)) a.second.second.first)
  have r : Seq Γ (atProbe 85 83) :=
    Seq.mp.liftTree ((allProbes.inst 85 (by decide +kernel)).inst 83 (by decide +kernel)).proof
  have rv := r.mp (Seq.pair (Seq.pair a.first (Seq.pair h.second u)) a.second.second.second)
  exact (boundedTwo 15 16 (fresh (by decide +kernel)) (fresh (by decide +kernel))
    u.first u.second (by decide +kernel) (Relativize.equiv lv rv)).intro.proof

def cut := conj (triangle 81 82 83) (here 85)
def point := imp (TransferCell.same 81 82 83) (tests 81 (iff (probe 85 82) (probe 85 83)))

def compare : Rule cut (reads 101 point) := by
  have h : Seq [cut] cut := Seq.top
  exact (Relativize.arrow ((Seq.mp.liftTree same).mp h.first)
    ((Seq.mp.liftTree probeIff).mp h)).intro.proof

def coord := conj (mem 82 86) (mem 83 86)
def base := triangle 81 86 85
def atLevel : Rule base (reads 101 (TransferCell.atLevel 81 86 85)) := by
  let Γ := [coord,base]
  have h : Seq Γ base := Seq.top.weak
  have c : Seq Γ coord := Seq.top
  have t := h.second.second
  have a : Seq Γ (RelativeCell.down 86 82) :=
    Seq.mp.liftTree ((RelativeCell.trans.inst 86 (by decide +kernel)).inst 82 (by decide +kernel)).proof
  have b : Seq Γ (RelativeCell.down 86 83) :=
    Seq.mp.liftTree ((RelativeCell.trans.inst 86 (by decide +kernel)).inst 83 (by decide +kernel)).proof
  have u := ((a.mp h.first).mp t.first).mp c.first
  have v := ((b.mp h.first).mp t.first).mp c.second
  have d : Seq Γ cut := Seq.pair
    (Seq.pair h.first (Seq.pair h.second.first (Seq.pair u v))) t.second
  exact (boundedTwo 82 83 (fresh (by decide +kernel)) (fresh (by decide +kernel))
    u v (by decide +kernel) ((Seq.mp.liftTree compare).mp d)).intro.proof

end LTF.UG2.RelativeTests
