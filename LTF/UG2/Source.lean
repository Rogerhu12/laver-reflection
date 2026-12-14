import LTF.UG2.Focus

/-! Source of the two bounded comparisons. T is only a piece of y.
It need not be a function or itself denote an elementary embedding. -/
namespace LTF.UG2.Source
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open Descent (edge)
open Relation (fresh)
open TransferCell (same probe reads preserves admissible expands atLevel flip)
open Focus (sub)

set_option maxRecDepth 8192

def fits (v : Nat) := tests v (all 79 (imp (Lift.ordered 79 15 16) (mem 79 61)))
private def cellFits := all 79 (imp (Lift.ordered 79 15 16) (mem 79 61))
private def small (b : Nat) := conj (mem b 61) (conj cellFits (same 61 42 65))
private def test (b : Nat) := imp (small b) (iff (probe 42 b) (probe 65 b))

private def reduction : Tree (all 63 (test 63)) := by
  have h : Seq [] (all 44 (all 68 (imp TransferCell.view
      (iff (probe 44 63) (probe 68 63))))) :=
    ⟨.generalize 44 (.generalize 68 TransferCell.replaceGraph)⟩
  have k : Seq [] (test 63) := (h.inst 42 (by decide +kernel)).inst 65 (by decide +kernel)
  exact .generalize 63 k.proof

def power := conj (same 61 42 65) (conj (sub 61 D) (preserves D 42))
private def wider : Rule (conj (admissible 81 61 65) power) (admissible 81 D 42) := by
  let p := conj (admissible 81 61 65) power
  have h : Seq [p] p := Seq.top
  have u := h.second.second.first
  have a := h.first.second
  have b : Seq [p] (imp (mem 81 61) (mem 81 D)) := u.inst 81 (by decide +kernel)
  have d : Seq [p] (sub 81 D) := Seq.gen 84
    (Seq.intro (u.spec.weak.mp (a.first.spec.weak.mp Seq.top))) (fresh (by decide +kernel))
  have f : Seq [p] (TransferCell.fits 81 D) := by
    let Γ := [Lift.ordered 79 15 16,inSquare 81,p]
    have j : Seq Γ (imp (mem 79 61) (mem 79 D)) := u.weak.weak.inst 79 (by decide +kernel)
    have g := j.mp (((a.second.first.weak.weak.spec.spec.mp Seq.top.weak).spec).mp Seq.top)
    have w := Seq.gen 79 g.intro (fresh (by decide +kernel))
    exact Seq.gen 15 (Seq.gen 16 w.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have e : Seq [p] (expands 81 42) := by
    have s : Seq [p] (imp (conj (mem 81 61) (mem 87 61))
        (iff (edge 42 81 87) (edge 65 81 87))) :=
      (h.second.first.inst 81 (by decide +kernel)).inst 87 (by decide +kernel)
    have z : Seq [p] (imp (mem 87 81) (mem 87 61)) := a.first.inst 87 (by decide +kernel)
    have k := (s.weak.mp (Seq.pair h.first.first.weak (z.weak.mp Seq.top))).second
    exact Seq.gen 87 (Seq.intro (k.mp (a.second.second.spec.weak.mp Seq.top))) (fresh (by decide +kernel))
  exact (Seq.pair (b.mp h.first.first) (Seq.pair d (Seq.pair f e))).intro.proof

private def state := [inSquare 81,same 81 82 83,conj (mem 82 61) (mem 83 61),
  admissible 81 61 65,power]

private def coherence : Seq state (iff (probe 65 82) (probe 65 83)) := by
  have s : Seq state power := Seq.top.weak.weak.weak.weak
  have w : Seq state (admissible 81 61 65) := Seq.top.weak.weak.weak
  have z : Seq state (conj (mem 82 61) (mem 83 61)) := Seq.top.weak.weak
  have e : Seq state (same 81 82 83) := Seq.top.weak
  have g : Seq state (inSquare 81) := Seq.top
  have a : Seq state (imp (mem 82 61) (mem 82 D)) := s.second.first.inst 82 (by decide +kernel)
  have b : Seq state (imp (mem 83 61) (mem 83 D)) := s.second.first.inst 83 (by decide +kernel)
  have f := w.second.second.first.spec.spec.mp g
  have u := (Seq.mp.liftTree wider).mp (Seq.pair w s)
  have r := (s.second.second.spec.mp u).spec.spec
  have y := ((r.mp (Seq.pair (a.mp z.first) (b.mp z.second))).mp e).spec.spec.mp g
  have i : Seq state (test 82) := (Seq.mp.liftTree reduction).inst 82 (by decide +kernel)
  have j : Seq state (test 83) := (Seq.mp.liftTree reduction).inst 83 (by decide +kernel)
  have l := i.mp (Seq.pair z.first (Seq.pair f s.first))
  have m := j.mp (Seq.pair z.second (Seq.pair f s.first))
  exact TransferCell.chain (TransferCell.chain (flip l) y) m

def restrictCoherence : Rule power (preserves 61 65) := by
  have a := Seq.gen 15 (Seq.gen 16 coherence.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have b := Seq.gen 82 (Seq.gen 83 a.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 81 b.intro (fresh (by decide +kernel))).intro.proof

def entry := conj (same 60 46 64) (conj (reads 60 46 42 62)
  (conj (mem 62 61) (conj (fits 60) (same 61 42 65))))

def restrictRead : Rule entry (reads 60 64 65 62) := by
  have h : Seq [inSquare 60,entry] entry := Seq.top.weak
  have u : Seq [inSquare 60,entry] (inSquare 60) := Seq.top
  have d := h.first.spec.spec.mp u
  have k := h.second.first.spec.spec.mp u
  have v := h.second.second
  have e : Seq [inSquare 60,entry] (test 62) :=
    (Seq.mp.liftTree reduction).inst 62 (by decide +kernel)
  have b := e.mp (Seq.pair v.first (Seq.pair (v.second.first.spec.spec.mp u) v.second.second))
  have r := TransferCell.chain (TransferCell.chain (flip d) k) b
  exact (Seq.gen 15 (Seq.gen 16 r.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

/-- Reading a product on an actual level from the chosen piece. -/
def window (x y t z : Nat) := conj (sub 60 D)
  (conj (acts x y z) (tests 60 (Focus.source x y t)))
def read : Rule (window 41 46 64 47) (reads 60 47 41 64) := by
  let p := window 41 46 64 47
  have h : Seq [inSquare 60,p] p := Seq.top.weak
  have w : Seq [inSquare 60,p] (inSquare 60) := Seq.top
  have a : Seq [inSquare 60,p] (imp (mem 15 60) (mem 15 D)) :=
    h.first.inst 15 (by decide +kernel)
  have b : Seq [inSquare 60,p] (imp (mem 16 60) (mem 16 D)) :=
    h.first.inst 16 (by decide +kernel)
  have c := h.second.first.second.spec.spec.mp (Seq.pair (a.mp w.first) (b.mp w.second))
  have t := (Seq.mp.liftTree Focus.left).mp (h.second.second.spec.spec.mp w)
  have r := TransferCell.chain c t
  exact (Seq.gen 15 (Seq.gen 16 r.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def readMiddle : Rule (window 42 43 62 46) (reads 60 46 42 62) := by
  have h : Seq [] (all 41 (all 46 (all 64 (all 47
      (imp (window 41 46 64 47) (reads 60 47 41 64)))))) :=
    ⟨.generalize 41 (.generalize 46 (.generalize 64 (.generalize 47 read)))⟩
  exact ((((h.inst 42 (by decide +kernel)).inst 43 (by decide +kernel)).inst 62 (by decide +kernel)).inst 46
    (by decide +kernel)).proof

private def within := conj (sub 60 D) (piece 46 60 64)
def restrict : Rule within (same 60 46 64) := by
  have h : Seq [inSquare 60,within] within := Seq.top.weak
  have w : Seq [inSquare 60,within] (inSquare 60) := Seq.top
  have a : Seq [inSquare 60,within] (imp (mem 15 60) (mem 15 D)) :=
    h.first.inst 15 (by decide +kernel)
  have b : Seq [inSquare 60,within] (imp (mem 16 60) (mem 16 D)) :=
    h.first.inst 16 (by decide +kernel)
  have c := h.second.second.spec.spec.mp (Seq.pair (a.mp w.first) (b.mp w.second))
  have z := Seq.pair (Seq.intro (c.second.weak.mp (Seq.pair w.weak Seq.top)))
    (Seq.intro (c.first.weak.mp Seq.top).second)
  exact (Seq.gen 15 (Seq.gen 16 z.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def restrictOther : Rule (conj (sub 61 D) (piece 42 61 65)) (same 61 42 65) := by
  have h : Seq [] (all 60 (all 46 (all 64 (imp within (same 60 46 64))))) :=
    ⟨.generalize 60 (.generalize 46 (.generalize 64 restrict))⟩
  exact (((h.inst 61 (by decide +kernel)).inst 42 (by decide +kernel)).inst 65 (by decide +kernel)).proof

def inputs := conj (window 42 43 62 46) (conj (piece 46 60 64)
  (conj (piece 42 61 65) (conj (sub 61 D)
    (conj (mem 62 61) (conj (fits 60) (preserves D 42))))))

def derive : Rule inputs TransferCell.origin := by
  have h : Seq [inputs] inputs := Seq.top
  have s := h.second.second
  have w := s.second.second
  have a := (Seq.mp.liftTree restrict).mp (Seq.pair h.first.first h.second.first)
  have b := (Seq.mp.liftTree restrictOther).mp (Seq.pair s.second.first s.first)
  have c := (Seq.mp.liftTree readMiddle).mp h.first
  have d := (Seq.mp.liftTree restrictRead).mp
    (Seq.pair a (Seq.pair c (Seq.pair w.first (Seq.pair w.second.first b))))
  have e := (Seq.mp.liftTree restrictCoherence).mp
    (Seq.pair b (Seq.pair s.second.first w.second.second))
  exact (Seq.pair d e).intro.proof

end LTF.UG2.Source
