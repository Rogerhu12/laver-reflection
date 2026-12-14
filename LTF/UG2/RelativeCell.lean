import LTF.UG2.Relativize
import LTF.UG2.RelativePairs
import LTF.UG2.Stable
import LTF.UG2.TransferCell

/-! Relativization of the two atomic tests. The outer witness in
a graph entry lies in its graph. The outer witness in a probe is the
ordered pair of two given coordinates. -/
namespace LTF.UG2.RelativeCell
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (inSquare cell)
open Descent (edge)
open Relation (fresh)
open Relativize (rel boundedEx ident)
open TransferCell (probe)

set_option maxRecDepth 8192

def good (u : Nat) := Stable.closed u
def reads (u : Nat) (p : Formula) := iff p (rel u p)
def here (x : Nat) := mem x 101

def down (x y : Nat) := imp (good 101) (imp (here x) (imp (mem y x) (here y)))
def trans : Seq [] (all 100 (all 102 (down 100 102))) := by
  have h : Seq [good 101] (good 101) := Seq.top
  have u : Seq [good 101] (imp (here 100) (all 41 (imp (mem 41 100) (here 41)))) :=
    h.first.inst 100 (by decide +kernel)
  have v : Seq [here 100,good 101] (imp (mem 102 100) (here 102)) :=
    (u.weak.mp Seq.top).inst 102 (by decide +kernel)
  exact ⟨.generalize 100 (.generalize 102 v.intro.intro.proof)⟩

def triangle (x y z : Nat) := conj (good 101) (conj (here x) (conj (here y) (here z)))
def pair (w : Nat) := Lift.ordered w 15 16

private def visible (w : Nat) := imp (conj (Endpoint.trans 101)
  (conj (here w) (inSquare 101))) (reads 101 (pair w))
private def allPairs : Seq [] (all 100 (visible 100)) :=
  ⟨.generalize 100 RelativePairs.visible⟩

private def entry : Rule (triangle 100 15 16) (reads 101 (cell 100)) := by
  let s := triangle 100 15 16
  have h : Seq [s] s := Seq.top
  have t : Seq [s] (down 100 7) := Seq.mp.liftTree (trans.spec.inst 7 (by decide +kernel)).proof
  have k := (t.mp h.first).mp h.second.first
  have a : Seq [mem 7 100,s] (here 7) := k.weak.mp Seq.top
  have g : Seq [mem 7 100,s] (visible 7) := Seq.mp.liftTree (allPairs.inst 7 (by decide +kernel)).proof
  have m := g.mp (Seq.pair h.first.first.weak (Seq.pair a h.second.second.weak))
  exact (boundedEx 7 (fresh (by decide +kernel)) a (ident _) m).intro.proof

def atEntry (t x y : Nat) := imp (triangle t x y) (reads 101 (edge t x y))
def allEntries : Seq [] (all 100 (all 15 (all 16 (atEntry 100 15 16)))) :=
  ⟨.generalize 100 (.generalize 15 (.generalize 16 entry))⟩

def ordered : Rule (conj (Endpoint.trans 101) (conj (here 79) (inSquare 101)))
    (reads 101 (pair 79)) :=
  (allPairs.inst 79 (by decide +kernel)).proof

def atProbe (t b : Nat) := imp (conj (triangle t 15 16) (here b)) (reads 101 (probe t b))
private def boundedProbe : Tree (atProbe 100 102) := by
  let s := conj (triangle 100 15 16) (here 102)
  have h : Seq [s] s := Seq.top
  have a := h.first.first
  have u := h.first.second.second
  have v : Seq [pair 79,s] (here 79) := (a.second.first.spec.spec.mp u).spec.weak.mp Seq.top
  have d : Seq [here 79,s] (reads 101 (pair 79)) :=
    (Seq.mp.liftTree ordered).mp (Seq.pair a.first.weak (Seq.pair Seq.top u.weak))
  have j : Seq [pair 79,s] (atEntry 100 102 79) :=
    Seq.mp.liftTree ((allEntries.spec.inst 102 (by decide +kernel)).inst 79 (by decide +kernel)).proof
  have g := j.mp (Seq.pair a.weak (Seq.pair h.first.second.first.weak (Seq.pair h.second.weak v)))
  exact (boundedEx 79 (fresh (by decide +kernel)) v d g).intro.proof

def allProbes : Seq [] (all 100 (all 102 (atProbe 100 102))) :=
  ⟨.generalize 100 (.generalize 102 boundedProbe)⟩

def tested := conj (good 101) (here 81)
def square : Rule tested (imp (inSquare 81) (inSquare 101)) := by
  have h : Seq [tested] tested := Seq.top
  have u : Seq [tested] (down 81 15) :=
    Seq.mp.liftTree ((trans.inst 81 (by decide +kernel)).inst 15 (by decide +kernel)).proof
  have v : Seq [tested] (down 81 16) :=
    Seq.mp.liftTree ((trans.inst 81 (by decide +kernel)).inst 16 (by decide +kernel)).proof
  have k : Seq [inSquare 81,tested] (inSquare 81) := Seq.top
  exact (Seq.pair (((u.mp h.first).mp h.second).weak.mp k.first)
    (((v.mp h.first).mp h.second).weak.mp k.second)).intro.intro.proof

end LTF.UG2.RelativeCell
