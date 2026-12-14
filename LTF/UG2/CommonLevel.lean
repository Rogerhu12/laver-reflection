import LTF.UG2.Agreement

/-! Select the smaller of two levels for a comparison. Only the
coordinate pair being tested has to lie in both levels. -/
namespace LTF.UG2.CommonLevel
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D inSquare tests)
open Agreement (localLaw level)
open Focus (sub common)
open Relation (fresh)

set_option maxRecDepth 8192

def included := all 81 (imp (level 81) (sub 81 D))
def nested := all 121 (imp (level 121) (imp (neg (sub 121 60)) (sub 60 121)))
def small (y : Nat) := all 121 (all 122 (imp (pieceAt y 121 122) (mem 122 D)))
def bounds (x : Nat) := conj (level 60) (conj included (conj nested (localLaw x)))

private def atBoth := conj (inSquare 60) (conj (inSquare 121) (level 121))
private def leftChoice : Rule (conj (sub 60 121) (conj atBoth (bounds 41)))
    (ex 80 (common 41 80)) := by
  let p := conj (sub 60 121) (conj atBoth (bounds 41))
  have h : Seq [p] p := Seq.top
  have k := h.second.second
  have m : Seq [p] (imp (level 60) (sub 60 D)) := k.second.first.inst 60 (by decide +kernel)
  have f : Seq [p] (imp (level 60) (TransferCell.atLevel 60 D 41)) :=
    k.second.second.second.inst 60 (by decide +kernel)
  have d : Seq [p] (sub 60 60) := Seq.gen 84 (Seq.self _) (fresh (by decide +kernel))
  have r : Seq [p] (common 41 60) := Seq.pair h.second.first.first (Seq.pair (m.mp k.first)
    (Seq.pair h.first (Seq.pair d (f.mp k.first))))
  let n := all 80 (neg (common 41 80))
  have w : Seq [n,p] n := Seq.top
  exact (Seq.deny r.weak (w.inst 60 (by decide +kernel))).intro.proof

private def rightChoice : Rule (conj (sub 121 60) (conj atBoth (bounds 41)))
    (ex 80 (common 41 80)) := by
  let p := conj (sub 121 60) (conj atBoth (bounds 41))
  have h : Seq [p] p := Seq.top
  have k := h.second.second
  have l := h.second.first.second
  have m : Seq [p] (imp (level 121) (sub 121 D)) := k.second.first.inst 121 (by decide +kernel)
  have f : Seq [p] (imp (level 121) (TransferCell.atLevel 121 D 41)) :=
    k.second.second.second.inst 121 (by decide +kernel)
  have d : Seq [p] (sub 121 121) := Seq.gen 84 (Seq.self _) (fresh (by decide +kernel))
  have r : Seq [p] (common 41 121) := Seq.pair l.first (Seq.pair (m.mp l.second)
    (Seq.pair d (Seq.pair h.first (f.mp l.second))))
  let n := all 80 (neg (common 41 80))
  have w : Seq [n,p] n := Seq.top
  exact (Seq.deny r.weak (w.inst 121 (by decide +kernel))).intro.proof

private def choose : Rule (conj atBoth (bounds 41)) (ex 80 (common 41 80)) := by
  let p := conj atBoth (bounds 41)
  let q := ex 80 (common 41 80)
  have h : Seq [p] p := Seq.top
  have u := h.second.second.second.first.spec.mp h.first.second.second
  have n : Seq [neg q,p] (neg (sub 121 60)) :=
    Seq.deny ((Seq.mp.liftTree rightChoice).mp (Seq.pair Seq.top h.weak.weak)) Seq.top.weak
  have a := (Seq.mp.liftTree leftChoice).mp (Seq.pair (u.weak.mp n) h.weak)
  exact (Seq.raa a Seq.top).intro.proof

private def forgetPiece : Rule (pieceAt 46 121 122) (level 121) :=
  Stage.liftEx 128 project

def matchAll : Rule (conj (bounds 41) (small 46)) (tests 60 (Focus.matching 41 46)) := by
  let p := conj (bounds 41) (small 46)
  let Γ := [inSquare 121,pieceAt 46 121 122,inSquare 60,p]
  have h : Seq Γ p := Seq.top.weak.weak.weak
  have a : Seq Γ (pieceAt 46 121 122) := Seq.top.weak
  have d := (Seq.mp.liftTree forgetPiece).mp a
  have w : Seq Γ atBoth := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top d)
  have v := (Seq.mp.liftTree choose).mp (Seq.pair w h.first)
  have k := Seq.pair (h.second.spec.spec.mp a) v
  have t := Seq.gen 121 (Seq.gen 122 k.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 15 (Seq.gen 16 t.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def context (x y t : Nat) := conj (bounds x) (conj (small y) (pieceAt y 60 t))
def allSources : Rule (context 41 46 64) (tests 60 (Focus.source 41 46 64)) := by
  let p := context 41 46 64
  have h : Seq [p] p := Seq.top
  have a := (Seq.mp.liftTree matchAll).mp (Seq.pair h.first h.second.first)
  have b : Seq [p] (imp (pieceAt 46 60 64) (mem 64 D)) :=
    (h.second.first.inst 60 (by decide +kernel)).inst 64 (by decide +kernel)
  have v : Seq [inSquare 60,p] (Focus.source 41 46 64) :=
    Seq.pair h.second.second.weak (Seq.pair Seq.top
      (Seq.pair (b.mp h.second.second).weak (a.spec.spec.weak.mp Seq.top)))
  exact (Seq.gen 15 (Seq.gen 16 v.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def universal : Tree (all 41 (all 46 (all 64 (imp (context 41 46 64)
    (tests 60 (Focus.source 41 46 64)))))) :=
  .generalize 41 (.generalize 46 (.generalize 64 allSources))

end LTF.UG2.CommonLevel
