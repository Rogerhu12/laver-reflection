import LTF.C.Readout.Table
import LTF.C.Readout.Right

/-!
# The generator column

The return index in slot 1 is the last table label, not the table size.
Increment a label strictly below this endpoint. At the endpoint the
product is the unit and has label zero, including in the two-element case.
-/
namespace LTF.C.Hilbert.Readout.FirstColumn
open Formula
open Descent (edge I)
open Stage (g mul)
open Orbit (Q)
open OrbitCover (le interval)
open Coordinates (label)
open Table (cell inRange triple action)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def one (i : Nat) := ex 14 (conj (vacuous 14) (succAt 14 i))
def step := all 70 (imp (mem 70 1) (all 72 (imp (succAt 70 72) (cell 70 71 72))))
def wrap := all 72 (imp (vacuous 72) (cell 1 71 72))
def laws := all 71 (imp (one 71) (conj step wrap))

private def initial := conj (vacuous 14) (succAt 14 71)
private def ctx := [initial,Reduction.positive,Reduction.data]
private def fixed := conj (inRange 71) (label 71 g)

private def origin : Seq ctx (edge Q 14 g) := by
  have d : Seq ctx Reduction.data := Seq.top.weak.weak
  have a : Seq ctx initial := Seq.top
  have h := d.second.second.second.first.first.second.second
  have b : Seq ctx (imp (vacuous 14)
      (conj (edge Q 14 g) (conj (all 15 (imp (edge Q 14 15) (eq 15 g)))
        (all 15 (imp (edge Right.P 14 15) (eq 15 g)))))) :=
    h.inst 14 (by decide)
  exact (b.mp a.first).first

private def before : Seq ctx (mem 14 1) := by
  have d : Seq ctx Reduction.data := Seq.top.weak.weak
  have p : Seq ctx Reduction.positive := Seq.top.weak
  have a : Seq ctx initial := Seq.top
  have f : Seq ctx (imp (Statement.inductiveAtZero.change 0 1) (interval 1)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 1 (by decide)
  have b : Seq ctx (imp (vacuous 14) (inRange 14)) :=
    (f.mp p.first).first.inst 14 (by decide)
  have c := ((Seq.mp.liftTree LeftGraph.derive).mp d).second.second.first
  have y : Seq ctx (imp (edge Q 1 g) (imp (edge Q 1 I) (eq g I))) :=
    ((c.inst 1 (by decide)).inst g (by decide)).inst I (by decide)
  have u : Seq (neg (mem 14 1)::ctx) (edge Q 1 g) :=
    eqMove ((b.mp a.first).weak.mp Seq.top) origin.weak (by decide)
  exact Seq.raa ((y.weak.mp u).mp p.second.first.weak)
    ((Seq.mp.liftTree RightPower.generator).mp d).weak

private def generator : Seq ctx fixed := by
  have p : Seq ctx Reduction.positive := Seq.top.weak
  have a : Seq ctx initial := Seq.top
  have f : Seq ctx (imp (Statement.inductiveAtZero.change 0 1) (interval 1)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 1 (by decide)
  have b : Seq ctx (imp (mem 14 1) (imp (succAt 14 71) (inRange 71))) :=
    ((f.mp p.first).second.inst 14 (by decide)).inst 71 (by decide)
  have e : Seq ctx (Coordinates.entry 14 71 g) := Seq.pair before (Seq.pair a.second origin)
  have z : Seq ctx (Coordinates.positive 71 g) := by
    apply Seq.deny e.weak
    let n := all 16 (neg (Coordinates.entry 16 71 g))
    exact (Seq.top : Seq (n::ctx) n).inst 14 (by decide)
  exact Seq.pair ((b.mp before).mp a.second) z.weak.intro

def oneLabel : Tree (imp Reduction.data (imp Reduction.positive (all 71 (imp (one 71) fixed)))) := by
  have b : Seq [one 71,Reduction.positive,Reduction.data] fixed :=
    Seq.obtainEx Seq.top (generator.intro.weak.weak.mp Seq.top) (fresh (by decide)) (by decide)
  exact (Seq.gen 71 b.intro (fresh (by decide))).intro.intro.proof

def column := all 70 (all 81 (all 83 (imp (label 70 81)
  (imp (edge Q 70 83) (mul 81 g 83)))))
private def colData := conj Stage.origin (conj (mul I g g) LeftGraph.next)
private def colCtx := [edge Q 70 83,label 70 81,colData]

private def zeroCase : Seq (Coordinates.atZero 70 81::colCtx) (mul 81 g 83) := by
  let Γ := Coordinates.atZero 70 81::colCtx
  have h : Seq Γ colData := Seq.top.weak.weak.weak
  have a : Seq Γ (Coordinates.atZero 70 81) := Seq.top
  have p : Seq Γ (edge Q 70 83) := Seq.top.weak
  have b : Seq Γ (imp (vacuous 70)
      (conj (edge Q 70 g) (conj (all 15 (imp (edge Q 70 15) (eq 15 g)))
        (all 15 (imp (edge Right.P 70 15) (eq 15 g)))))) :=
    h.first.inst 70 (by decide)
  have f : Seq Γ (imp (edge Q 70 83) (eq 83 g)) :=
    (b.mp a.first).second.first.inst 83 (by decide)
  let Δ := neg (mul 81 g 83)::Γ
  have n : Seq Δ (neg (mul I g 83)) :=
    eqMove a.second.weak (Seq.top : Seq Δ (neg (mul 81 g 83))) (by decide)
  have m : Seq Δ (neg (mul I g g)) := eqMove (f.mp p).weak n (by decide)
  exact Seq.raa h.second.first.weak m

private def succCase : Seq (neg (Coordinates.atZero 70 81)::colCtx) (mul 81 g 83) := by
  let Γ := neg (Coordinates.atZero 70 81)::colCtx
  have h : Seq Γ colData := Seq.top.weak.weak.weak
  have t : Seq Γ (label 70 81) := Seq.top.weak.weak
  have p : Seq Γ (edge Q 70 83) := Seq.top.weak
  have f : Seq Γ (imp (edge Q 16 81) (all 5 (imp (succAt 16 5)
      (all 4 (iff (edge Q 5 4) (mul 81 g 4)))))) :=
    (h.second.second.inst 16 (by decide)).inst 81 (by decide)
  apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide)) (by decide)
  let Δ := Coordinates.entry 16 70 81::Γ
  have a : Seq Δ (Coordinates.entry 16 70 81) := Seq.top
  have z : Seq Δ (imp (succAt 16 70) (all 4 (iff (edge Q 70 4) (mul 81 g 4)))) :=
    (f.weak.mp a.second.second).inst 70 (by decide)
  have r : Seq Δ (iff (edge Q 70 83) (mul 81 g 83)) :=
    (z.mp a.second.first).inst 83 (by decide)
  exact r.first.mp p.weak

private def col : Tree (imp colData column) := by
  have b : Seq (neg (mul 81 g 83)::colCtx) (neg (Coordinates.atZero 70 81)) :=
    Seq.deny (zeroCase.intro.weak.weak.mp Seq.top) Seq.top.weak
  have r : Seq colCtx (mul 81 g 83) := Seq.raa (succCase.intro.weak.mp b) Seq.top
  have t := Seq.gen 83 r.intro.intro (fresh (by decide))
  have d := Seq.gen 81 t (fresh (by decide))
  exact (Seq.gen 70 d (fresh (by decide))).intro.proof

def read : Tree (imp Reduction.data column) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have e : Seq [Reduction.data] (imp (Stage.elt g) (conj (mul I g g) (mul g I I))) :=
    h.second.first.second.second.first.inst g (by decide)
  have t := ((Seq.mp.liftTree LeftGraph.derive).mp h).second.second.second
  have d : Seq [Reduction.data] colData :=
    Seq.pair h.second.second.second.first.first.second.second
      (Seq.pair (e.mp h.second.first.first.second).first t)
  exact ((Seq.mp.liftTree col).mp d).intro.proof

def readNext : Tree (imp (succAt 70 72) (imp (label 72 83) (edge Q 70 83))) := by
  let Γ := [label 72 83,succAt 70 72]
  have a : Seq Γ (label 72 83) := Seq.top
  have s : Seq Γ (succAt 70 72) := Seq.top.weak
  have k : Seq Γ (iff (mem 70 72) (le 70 70)) := s.inst 70 (by decide)
  have m := k.second.mp (Seq.intro (Seq.ax (.refl 70)))
  have n : Seq Γ (neg (Coordinates.atZero 72 83)) := by
    let Δ := Coordinates.atZero 72 83::Γ
    have z : Seq Δ (Coordinates.atZero 72 83) := Seq.top
    exact Seq.deny m.weak (show Seq Δ (neg (mem 70 72)) from z.first.inst 70 (by decide))
  have d := Tree.generalize 17 (Tree.generalize 63 Coordinates.predecessor)
  have f : Seq Γ (imp (succAt 16 72) (imp (succAt 70 72) (eq 16 70))) :=
    ((Seq.mp.liftTree d).inst 70 (by decide)).inst 72 (by decide)
  have u : Seq Γ (edge Q 70 83) := by
    apply Seq.obtainEx (a.mp n) _ (fresh (by decide)) (by decide)
    let Δ := Coordinates.entry 16 72 83::Γ
    have b : Seq Δ (Coordinates.entry 16 72 83) := Seq.top
    exact eqMove ((f.weak.mp b.second.first).mp s.weak) b.second.second (by decide)
  exact u.intro.intro.proof

private def facts := conj fixed (conj column (conj (interval 1)
  (conj (edge Q 1 I) (conj Coordinates.atUnit (all 82 (imp (label 71 82) (eq 82 g)))))))
private def inside := [succAt 70 72,mem 70 1,facts]
private def internalCtx := triple 70 71 72 81 82 83::inside

private def insideProduct : Seq internalCtx (mul 81 82 83) := by
  have h : Seq internalCtx facts := Seq.top.weak.weak.weak
  have a : Seq internalCtx (triple 70 71 72 81 82 83) := Seq.top
  have t := (Seq.mp.liftTree readNext).mp (Seq.top.weak : Seq internalCtx (succAt 70 72))
  have m := (h.second.first.spec.spec.spec.mp a.first).mp (t.mp a.second.second)
  have e := h.second.second.second.second.second.spec.mp a.second.first
  let Γ := neg (mul 81 82 83)::internalCtx
  have n : Seq Γ (neg (mul 81 g 83)) :=
    eqMove e.weak (Seq.top : Seq Γ (neg (mul 81 82 83))) (by decide)
  exact Seq.raa m.weak n

private def increment : Seq [facts] step := by
  have h : Seq inside facts := Seq.top.weak.weak
  have a : Seq inside (mem 70 1) := Seq.top.weak
  have b : Seq inside (imp (mem 70 1) (imp (succAt 70 72) (inRange 72))) :=
    (h.second.second.first.second.inst 70 (by decide)).inst 72 (by decide)
  have x : Seq inside (action 70 71 72) := by
    apply Seq.gen 81 _ (fresh (by decide))
    apply Seq.gen 82 _ (fresh (by decide))
    apply Seq.gen 83 _ (fresh (by decide))
    exact insideProduct.intro
  have r : Seq inside (cell 70 71 72) :=
    Seq.pair (Seq.pair (Seq.intro (Seq.boom a.weak Seq.top)) h.first.first)
      (Seq.pair ((b.mp a).mp Seq.top) x)
  have k := Seq.gen 72 r.intro (fresh (by decide))
  exact Seq.gen 70 k.intro (fresh (by decide))

private def endpoint := [vacuous 72,facts]
private def wrapCtx := triple 1 71 72 81 82 83::endpoint

private def wrapProduct : Seq wrapCtx (mul 81 82 83) := by
  have h : Seq wrapCtx facts := Seq.top.weak.weak
  have a : Seq wrapCtx (triple 1 71 72 81 82 83) := Seq.top
  have p := h.second.second.second
  have b : Seq wrapCtx (imp (label 72 83) (iff (vacuous 72) (eq 83 I))) :=
    (p.second.first.inst 72 (by decide)).inst 83 (by decide)
  have d := (b.mp a.second.second).first.mp (Seq.top.weak : Seq wrapCtx (vacuous 72))
  have e := p.second.second.spec.mp a.second.first
  have z : Seq wrapCtx (imp (label 1 81) (imp (edge Q 1 I) (mul 81 g I))) :=
    ((h.second.first.inst 1 (by decide)).spec).inst I (by decide)
  let Γ := neg (mul 81 82 83)::wrapCtx
  have n : Seq Γ (neg (mul 81 g 83)) :=
    eqMove e.weak (Seq.top : Seq Γ (neg (mul 81 82 83))) (by decide)
  have t : Seq Γ (neg (mul 81 g I)) := eqMove d.weak n (by decide)
  exact Seq.raa ((z.mp a.first).mp p.first).weak t

private def reset : Seq [facts] wrap := by
  have h : Seq endpoint facts := Seq.top.weak
  have z : Seq endpoint (imp (vacuous 72) (inRange 72)) :=
    h.second.second.first.first.inst 72 (by decide)
  have x : Seq endpoint (action 1 71 72) := by
    apply Seq.gen 81 _ (fresh (by decide))
    apply Seq.gen 82 _ (fresh (by decide))
    apply Seq.gen 83 _ (fresh (by decide))
    exact wrapProduct.intro
  have r : Seq endpoint (cell 1 71 72) :=
    Seq.pair (Seq.pair (Seq.intro (Seq.ax (.refl 1))) h.first.first)
      (Seq.pair (z.mp Seq.top) x)
  exact Seq.gen 72 r.intro (fresh (by decide))

private def fix : Tree (imp Reduction.data (imp Reduction.positive (imp (one 71) facts))) := by
  let Γ := [one 71,Reduction.positive,Reduction.data]
  have d : Seq Γ Reduction.data := Seq.top.weak.weak
  have p : Seq Γ Reduction.positive := Seq.top.weak
  have y := (((Seq.mp.liftTree oneLabel).mp d).mp p).spec.mp (Seq.top : Seq Γ (one 71))
  have k := ((Seq.mp.liftTree Coordinates.derive).mp d).mp p
  have t : Seq Γ (imp (label 71 82) (imp (label 71 g) (eq 82 g))) :=
    ((k.second.second.first.inst 71 (by decide)).inst 82 (by decide)).inst g (by decide)
  have f : Seq Γ (imp (Statement.inductiveAtZero.change 0 1) (interval 1)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 1 (by decide)
  have b := (Seq.mp.liftTree Coordinates.isZero).mp p
  have same := Seq.gen 82 (Seq.intro ((t.weak.mp Seq.top).mp y.second.weak)) (fresh (by decide))
  have w : Seq Γ facts := Seq.pair y (Seq.pair ((Seq.mp.liftTree read).mp d)
    (Seq.pair (f.mp p.first) (Seq.pair p.second.first
      (Seq.pair b same))))
  exact w.intro.intro.intro.proof

def derive : Tree (imp Reduction.data (imp Reduction.positive laws)) := by
  let Γ := [one 71,Reduction.positive,Reduction.data]
  have d : Seq Γ Reduction.data := Seq.top.weak.weak
  have p : Seq Γ Reduction.positive := Seq.top.weak
  have t := (((Seq.mp.liftTree fix).mp d).mp p).mp (Seq.top : Seq Γ (one 71))
  have r := (Seq.mp.liftTree (Seq.pair increment reset).intro.proof).mp t
  exact (Seq.gen 71 r.intro (fresh (by decide))).intro.intro.proof

end LTF.C.Hilbert.Readout.FirstColumn
