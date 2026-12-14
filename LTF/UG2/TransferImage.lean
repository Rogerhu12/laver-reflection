import LTF.UG2.Source

/-! Identify a selected probe of the trace with a cell of an actual
function value. The value itself may be above the original level. -/
namespace LTF.UG2.TransferImage
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare describes)
open Descent (edge)
open Relation (fresh)
open TransferCell (same probe reads flip)

set_option maxRecDepth 8192

def value (t v : Nat) := conj (mem t D) (conj (edge 73 t v)
  (all 18 (imp (edge 73 t 18) (eq 18 v))))
def pairs := all 79 (imp (Lift.ordered 79 15 16) (mem 79 D))
def description := describes D 41 73
def given (t v : Nat) := conj pairs (conj description (value t v))
private def item := Lift.ordered 79 15 16

private def exactAt : Rule (given 64 67)
    (imp item (iff (edge 41 64 79) (mem 79 67))) := by
  let Γ := [item,given 64 67]
  have h : Seq Γ (given 64 67) := Seq.top.weak
  have t := h.second.second
  have g : Seq Γ (imp (conj (mem 64 D) (mem 79 D))
      (iff (edge 41 64 79) (ex 18 (conj (edge 73 64 18) (mem 79 18))))) :=
    (h.second.first.inst 64 (by decide +kernel)).inst 79 (by decide +kernel)
  have b := g.mp (Seq.pair t.first (h.first.spec.mp Seq.top))
  have d : Seq Γ (iff (edge 41 64 79) (mem 79 67)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx (b.first.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
      let Δ := conj (edge 73 64 18) (mem 79 18)::edge 41 64 79::Γ
      have w : Seq Δ (conj (edge 73 64 18) (mem 79 18)) := Seq.top
      exact eqMove (t.second.second.spec.weak.weak.mp w.first) w.second rfl
    · apply Seq.intro
      apply b.second.weak.mp
      have w : Seq (mem 79 67::Γ) (ex 67 (conj (edge 73 64 67) (mem 79 67))) :=
        Seq.witness 67 (Seq.pair t.second.first.weak Seq.top)
      exact Alpha.convert w (by decide +kernel)
  exact d.intro.intro.proof

def visible : Rule (given 64 67) (iff (probe 41 64) (cell 67)) := by
  let p := given 64 67
  have h : Seq [p] (imp item (iff (edge 41 64 79) (mem 79 67))) := ⟨exactAt⟩
  have d : Seq [p] (iff (probe 41 64) (cell 67)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
      let Γ := [conj item (edge 41 64 79),probe 41 64,p]
      have t : Seq Γ (conj item (edge 41 64 79)) := Seq.top
      have u := (h.weak.weak.mp t.first).first.mp t.second
      exact Alpha.convert (Seq.witness 79 (Seq.pair u t.first)) (by decide +kernel)
    · apply Seq.intro
      let Γ := [cell 67,p]
      have w : Seq Γ (ex 79 (conj (mem 79 67) item)) :=
        Alpha.convert (Seq.top : Seq Γ (cell 67)) (by decide +kernel)
      apply Seq.obtainEx w _ (fresh (by decide +kernel)) (by decide +kernel)
      have t : Seq (conj (mem 79 67) item::Γ) (conj (mem 79 67) item) := Seq.top
      have u := (h.weak.weak.mp t.second).second.mp t.first
      exact Seq.witness 79 (Seq.pair t.second u)
  exact d.intro.proof

def test := conj (Focus.source 41 46 64) (given 64 67)
def left : Rule test (iff (query 41 46) (cell 67)) := by
  have h : Seq [test] test := Seq.top
  have a := (Seq.mp.liftTree Focus.left).mp h.first
  have b := (Seq.mp.liftTree visible).mp h.second
  exact (TransferCell.chain a b).intro.proof

def view (y t z v : Nat) := conj (Source.window 41 y t z)
  (conj (tests 60 pairs) (conj description (value t v)))

private def compare : Rule (view 46 64 47 67) (same 60 47 67) := by
  let p := view 46 64 47 67
  have h : Seq [inSquare 60,p] p := Seq.top.weak
  have w : Seq [inSquare 60,p] (inSquare 60) := Seq.top
  have r := (Seq.mp.liftTree Source.read).mp h.first
  have t := (Seq.mp.liftTree visible).mp
    (Seq.pair (h.second.first.spec.spec.mp w) h.second.second)
  have a := TransferCell.chain (r.spec.spec.mp w) t
  exact (Seq.gen 15 (Seq.gen 16 a.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def general : Seq [] (all 46 (all 64 (all 47 (all 67
    (imp (view 46 64 47 67) (same 60 47 67)))))) :=
  ⟨.generalize 46 (.generalize 64 (.generalize 47 (.generalize 67 compare)))⟩

def small : Rule (view 43 62 45 66) (same 60 45 66) :=
  ((((general.inst 43 (by decide +kernel)).inst 62 (by decide +kernel)).inst 45
    (by decide +kernel)).inst 66 (by decide +kernel)).proof

def largeView := (view 42 65 44 68).change 60 61
def large : Rule largeView (same 61 44 68) := by
  have k : Seq [] (imp (view 42 65 44 68) (same 60 44 68)) :=
    (((general.inst 42 (by decide +kernel)).inst 65 (by decide +kernel)).inst 44 (by decide +kernel)).inst 68 (by decide +kernel)
  exact ((Seq.mp.liftTree (Δ := []) (.generalize 60 k.proof)).inst 61 (by decide +kernel)).proof

end LTF.UG2.TransferImage
