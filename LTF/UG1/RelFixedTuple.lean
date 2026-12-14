import LTF.UG1.RelQuantifier

/-! At a pointwise fixed set, transporting the padded assignment
leaves each old coordinate unchanged. The last coordinate need only
be sent to the specified image. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace Fixed
open Coordinate (total single singleAt)

def fixes := all 37 (imp (mem 37 30) (query 86 37 37))
def sub := all 37 (imp (mem 37 30) (mem 37 91))
def conditions := conj (succAt 100 70) (conj inside
  (conj image (conj (total 86 84) (conj fixes sub))))
def tuples := conj conditions (conj inputTuple (conj (padded 104 74 30 84) ambientTuple))
def transfer (i x y : Nat) := imp
  (conj (mem i 70) (conj (mem x 84) (conj (query 74 i x) (query 86 x y)))) (query 75 i y)

private def coordinate : Rule tuples (all 36 (all 51 (all 52 (transfer 36 51 52)))) := by
  have h : Seq [tuples] tuples := Seq.top
  let t := Tree.generalize 10 (Tree.generalize 11 (Tree.generalize 5
    (Tree.generalize 6 (Tree.generalize 3 Coordinate.coordinate))))
  have v : Seq [tuples] (imp (total 74 70) (imp (total 86 84)
      (imp (transports 86 70 74 75) (all 36 (all 51 (all 52 (transfer 36 51 52))))))) :=
    (((((Seq.mp.liftTree t).inst 74 (by decide +kernel)).inst 75 (by decide +kernel)).inst 86
      (by decide +kernel)).inst 70 (by decide +kernel)).inst 84 (by decide +kernel)
  have a := (v.mp h.second.second.first.first.first.second).mp h.first.second.second.second.first
  exact (a.mp h.second.second.second.second).intro.proof

private def last : Rule tuples (query 75 100 91) := by
  have h : Seq [tuples] tuples := Seq.top
  have a := (Seq.mp.liftTree coordinate).mp h
  have l : Seq [tuples] (transfer 100 30 91) :=
    ((a.inst 100 (by decide +kernel)).inst 30 (by decide +kernel)).inst 91 (by decide +kernel)
  have i := (Seq.mp.liftTree newIndex).mp h.first.first
  exact (l.mp (Seq.pair i (Seq.pair h.first.second.first.first
    (Seq.pair h.second.second.first.second.first h.first.second.second.first)))).intro.proof

private def old := all 36 (imp (mem 36 100)
  (all 37 (imp (query 104 36 37) (query 75 36 37))))

private def forward : Rule tuples old := by
  let Γ := [query 104 36 37,mem 36 100,tuples]
  have h : Seq Γ tuples := Seq.top.weak.weak
  have i : Seq Γ (mem 36 100) := Seq.top.weak
  have s : Seq Γ (succMember 36) := h.first.first.inst 36 (by decide +kernel)
  have a := s.second.mp (Seq.intro (Seq.boom i.weak Seq.top))
  have b := h.second.first.second.spec.spec.mp Seq.top
  have c := h.first.second.first.second.spec.mp b
  have f := h.first.second.second.second.second.first.spec.mp b
  have v : Seq Γ (imp (mem 36 100) (all 38 (iff (query 104 36 38) (query 74 36 38)))) :=
    h.second.second.first.second.second.inst 36 (by decide +kernel)
  have w : Seq Γ (iff (query 104 36 37) (query 74 36 37)) := (v.mp i).inst 37 (by decide +kernel)
  have k : Seq Γ (transfer 36 37 37) :=
    (((Seq.mp.liftTree coordinate).mp h).spec.inst 37 (by decide +kernel)).inst 37 (by decide +kernel)
  have z := k.mp (Seq.pair a (Seq.pair c (Seq.pair (w.first.mp Seq.top) f)))
  have y := Seq.gen 37 z.intro (clearSlots (by decide +kernel))
  exact (Seq.gen 36 y.intro (clearSlots (by decide +kernel))).intro.proof

private def agreement : Rule tuples (agreesOn 104 75 100) := by
  let Γ := [mem 36 100,tuples]
  have h : Seq Γ tuples := Seq.top.weak
  have i : Seq Γ (mem 36 100) := Seq.top
  have s : Seq Γ (succMember 36) := h.first.first.inst 36 (by decide +kernel)
  have a := s.second.mp (Seq.intro (Seq.boom i.weak Seq.top))
  have f := ((Seq.mp.liftTree forward).mp h).spec.mp i
  have u : Seq Γ (imp (total 75 70) (single 75 70)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 75 (by decide +kernel)).inst 70 (by decide +kernel)
  have v := (u.mp h.second.second.second.first.first.second).spec.mp a
  have k : Seq Γ (imp (query 75 36 37) (imp (query 75 36 38) (eq 37 38))) :=
    (v.inst 37 (by decide +kernel)).inst 38 (by decide +kernel)
  have y : Seq Γ (imp (query 104 36 38) (query 75 36 38)) := f.inst 38 (by decide +kernel)
  have b : Seq (query 75 36 38::Γ) (query 104 36 38) := by
    apply Seq.obtainEx (h.second.first.first.second.spec.mp i).weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let w := conj (query 104 36 37) (all 38 (imp (query 104 36 38) (eq 37 38)))
    have d : Seq (w::query 75 36 38::Γ) w := Seq.top
    have e := (k.weak.weak.mp (f.spec.weak.weak.mp d.first)).mp Seq.top.weak
    exact eqMove e d.first (by decide +kernel)
  have t := Seq.gen 38 (Seq.pair y b.intro) (clearSlots (by decide +kernel))
  have z := Seq.gen 36 t.intro (clearSlots (by decide +kernel))
  exact (Alpha.convert z (q := agreesOn 104 75 100) (by decide +kernel)).intro.proof

def fixedTuple : Rule tuples (RelSyntax.validPair 104 75 91 85) := by
  have h : Seq [tuples] tuples := Seq.top
  have x := Seq.intro (h.first.second.second.second.second.second.spec.weak.mp
    (h.second.first.second.spec.spec.weak.mp Seq.top))
  have y := Seq.gen 36 (Seq.gen 37 x (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  have a := Seq.pair h.second.first.first y
  have b := Seq.pair h.second.second.second.first (Seq.pair
    ((Seq.mp.liftTree last).mp h) ((Seq.mp.liftTree agreement).mp h))
  exact (Seq.pair a b).intro.proof

end Fixed
end LTF.UG1.Rel
