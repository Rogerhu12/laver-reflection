import LTF.UG4.Prefix

/-! Cleanliness bounds the coordinates of every edge, including
ones obtained outside the guarded square of a presentation. -/
namespace LTF.UG4.Visible
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Descent (edge)
open Ordered (op)
open Restriction (unordered)
open Prefix (fresh)
set_option maxRecDepth 8192

private def twice := unordered 8 37 37 10
private def once := singleton 8 37 10
private def repeatFirst : Rule once twice := by
  have h : Seq [once] once := Seq.top
  have f : Seq [mem 10 8,once] (imp (neg (eq 10 37)) (eq 10 37)) :=
    Seq.intro (h.spec.first.weak.weak.mp Seq.top.weak)
  have r : Seq [imp (neg (eq 10 37)) (eq 10 37),once] (eq 10 37) :=
    Seq.raa (Seq.top.weak.mp Seq.top) Seq.top
  exact (Seq.gen 10 (Seq.pair f.intro (h.spec.second.weak.mp r).intro)
    (fresh (by decide))).intro.proof

private def rest := conj (unordered 9 37 38 11) (unordered 7 8 9 12)
def wrapPair : Rule (Lift.ordered 7 37 38) (op 7 37 38) := by
  let p := conj once (ex 9 rest)
  have h : Seq [p] p := Seq.top
  have d : Seq [rest,p] (op 7 37 38) :=
    Alpha.convert (Seq.witness 8 (Seq.witness 9
      (Seq.pair ((Seq.mp.liftTree repeatFirst).mp h.first.weak) Seq.top))) (by decide)
  have z : Seq [p] (op 7 37 38) :=
    Seq.obtainEx h.second d (fresh (by decide)) (by decide)
  exact (Height.unpack [8] (Γ := []) z (by decide)).intro.proof

def norm := Tree.generalize 37 (Tree.generalize 38 wrapPair)
def rect (x y : Nat) := conj (mem x 30) (mem y 30)
private def item := conj (mem 7 47) (Lift.ordered 7 39 40)
private def observed := conj (rect 37 38) (Lift.ordered 7 37 38)
private def ctx := [item,Height.clean 47]

private def identify : Seq (observed::ctx) (rect 39 40) := by
  let Γ := observed::ctx
  have a : Seq Γ observed := Seq.top
  have b : Seq Γ item := Seq.top.weak
  have r : Seq Γ (imp (Lift.ordered 7 39 40) (op 7 39 40)) :=
    ((Seq.mp.liftTree norm).inst 39 (by decide)).inst 40 (by decide)
  let t := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have u : Seq Γ (imp (op 7 37 38) (imp (op 7 39 40) (conj (eq 37 39) (eq 38 40)))) :=
    (((((Seq.mp.liftTree t).inst 7 (by decide)).inst 37 (by decide)).inst 38
      (by decide)).inst 39 (by decide)).inst 40 (by decide)
  have e := (u.mp ((Seq.mp.liftTree wrapPair).mp a.second)).mp (r.mp b.second)
  exact Seq.pair (eqMove e.first a.first.first rfl) (eqMove e.second a.first.second rfl)

def bound : Rule (Height.clean 47) (imp (edge 47 39 40) (rect 39 40)) := by
  have h : Seq ctx (Height.clean 47) := Seq.top.weak
  have t : Seq ctx (imp (mem 7 47) (Height.keep 7)) := h.inst 7 (by decide)
  have a : Seq ctx item := Seq.top
  have z : Seq ctx (ex 37 (ex 38 observed)) := Alpha.convert (t.mp a.first) (by decide)
  have u := (Height.unpack [37,38] identify (by decide)).intro.mp z
  exact (Height.unpack [7] u (by decide)).intro.intro.proof

def every := Tree.generalize 47 (Tree.generalize 39 (Tree.generalize 40 bound))

def diag : Tree (all 47 (imp (Height.clean 47) (imp (edge 47 17 17) (mem 17 30)))) := by
  have a : Seq [Height.clean 47] (imp (Height.clean 47)
      (imp (edge 47 17 17) (rect 17 17))) :=
    (((Seq.mp.liftTree every).inst 47 (by decide)).inst 17 (by decide)).inst 17 (by decide)
  have d : Seq [edge 47 17 17,Height.clean 47] (rect 17 17) := (a.mp Seq.top).weak.mp Seq.top
  exact Tree.generalize 47 d.first.intro.intro.proof
end LTF.UG4.Visible
