import LTF.UG2.Arity.RelBound
import LTF.UG2.Arity.RelQuantifier

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelIntervals.lean. -/
/-! Mixed truth equations and the order on pairs of relations.
Use the first relation in positive positions and the second in negative
ones. The second coordinate is ordered by reverse inclusion. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Truth
open RelSyntax (atomRule three denial arrow universal quantify)

def negative (s b c : Nat) := all 54 (all 56 (imp (denial 101)
  (iff (query c 56 s) (neg (query b 54 s)))))
def implication (s a b c : Nat) := three (imp (arrow 101)
  (iff (query c 56 s) (imp (query b 54 s) (query a 55 s))))
def quantified (s a c : Nat) := three (imp (universal 100 101)
  (iff (query c 56 s) (quantify s 54 100 30 a 55)))
def clauses (s a b c : Nat) := conj (atomRule s 100 c 0 (eq 45 46))
  (conj (atomRule s 100 c 1 (mem 45 46))
    (conj (negative s b c) (conj (implication s a b c) (quantified s a c))))
def clean (r : Nat) := all 0 (imp (mem 0 r) (carrier 30 0))
def step (a b c : Nat) := conj (clean c)
  (all 47 (imp (Tuple.maps 47 100 30) (clauses 47 a b c)))
def sub (a b : Nat) := all 0 (imp (mem 0 a) (mem 0 b))
def le (a b c d : Nat) := conj (sub a c) (sub d b)
def advance (a b c d : Nat) := conj (step a b c) (step b a d)
def prefixed (a b c d : Nat) := conj (advance a b c d) (le c d a b)
def fixed (a b : Nat) := advance a b a b

def box := prefixed 60 61 62 63
def every (p : Formula) := all 60 (all 61 (all 62 (all 63 (imp box p))))
def above (a b : Nat) := every (le a b 60 61)
def floorTest := every (mem 0 60)
def ceilTest := neg (every (neg (mem 0 61)))
def floorLaw := all 0 (iff (mem 0 80) (conj (mem 0 67) floorTest))
def ceilLaw := all 0 (iff (mem 0 81) (conj (mem 0 67) ceilTest))
def limitData := conj (bounds 30 67) (conj floorLaw ceilLaw)

private def lower : Tree (ex 80 floorLaw) := by
  let p := floorTest
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have m : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset) (conj (mem 0 67) p)))) :=
    h.inst 67 (by decide +kernel)
  exact (convert m (q := ex 80 floorLaw) (by decide +kernel)).proof

private def upper : Tree (ex 81 ceilLaw) := by
  let p := ceilTest
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have m : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset) (conj (mem 0 67) p)))) :=
    h.inst 67 (by decide +kernel)
  exact (convert m (q := ex 81 ceilLaw) (by decide +kernel)).proof

def limitsExist : Tree (Height.block [67,80,81] limitData) := by
  have d : Seq [] (Height.block [67,80,81] limitData) := by
    apply Seq.obtainEx (Seq.mp.liftTree bounded) _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree lower) _ (clearSlots (by decide)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree upper) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 67 (Seq.witness 80 (Seq.witness 81
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact d.proof

def belowAll : Rule limitData (above 80 81) := by
  let Γ := [box,limitData]
  have h : Seq Γ limitData := Seq.top.weak
  have b : Seq Γ box := Seq.top
  have f := h.second.first.spec.first
  have g := h.second.second.spec.second
  have l : Seq (mem 0 80::Γ) (mem 0 60) :=
    (f.weak.mp Seq.top).second.spec.spec.spec.spec.mp b.weak
  have u : Seq (mem 0 61::Γ) (mem 0 81) := by
    have x := b.second.second.spec.weak.mp Seq.top
    have z := h.first.spec.weak.mp (b.first.second.first.spec.weak.mp x)
    have c : Seq (mem 0 61::Γ) ceilTest := by
      let n := every (neg (mem 0 61))
      have v : Seq (n::mem 0 61::Γ) n := Seq.top
      exact Seq.deny Seq.top.weak (v.spec.spec.spec.spec.mp b.weak.weak)
    exact g.weak.mp (Seq.pair z c)
  have t := Seq.pair (Seq.gen 0 l.intro (clearSlots (by decide +kernel)))
    (Seq.gen 0 u.intro (clearSlots (by decide +kernel)))
  have y := Seq.gen 62 (Seq.gen 63 t.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  exact (Seq.gen 60 (Seq.gen 61 y (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))).intro.proof

def greatest : Rule limitData (imp (advance 80 81 82 83)
    (imp (above 82 83) (le 82 83 80 81))) := by
  let Γ := [above 82 83,advance 80 81 82 83,limitData]
  have h : Seq Γ limitData := Seq.top.weak.weak
  have v : Seq Γ (advance 80 81 82 83) := Seq.top.weak
  have d : Seq Γ (above 82 83) := Seq.top
  have k := d.spec.spec.spec.spec
  have l : Seq (mem 0 82::Γ) (mem 0 80) := by
    have x := h.first.spec.weak.mp (v.first.first.spec.weak.mp Seq.top)
    have b : Seq (box::mem 0 82::Γ) (mem 0 60) :=
      (k.weak.weak.mp Seq.top).first.spec.mp Seq.top.weak
    have a := Seq.gen 62 (Seq.gen 63 b.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
    have c := Seq.gen 60 (Seq.gen 61 a (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
    exact h.second.first.spec.second.weak.mp (Seq.pair x c)
  have u : Seq (mem 0 81::Γ) (mem 0 83) := by
    let Δ := neg (mem 0 83)::mem 0 81::Γ
    have b : Seq (box::Δ) (neg (mem 0 61)) :=
      Seq.deny ((k.weak.weak.weak.mp Seq.top).second.spec.weak.mp Seq.top) Seq.top.weak.weak
    have a := Seq.gen 62 (Seq.gen 63 b.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
    have c := Seq.gen 60 (Seq.gen 61 a (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
    exact Seq.raa c (h.second.second.spec.first.weak.weak.mp Seq.top.weak).second
  have t := Seq.pair (Seq.gen 0 l.intro (clearSlots (by decide +kernel)))
    (Seq.gen 0 u.intro (clearSlots (by decide +kernel)))
  exact t.intro.intro.intro.proof

end Truth
end LTF.UG2.Arity
