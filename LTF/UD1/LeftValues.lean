import LTF.U1.Readout
import LTF.C.Growth

/-! The zero-based enumeration E used in D01–D04. It is single-valued
even on inputs whose naturalness has not been separately assumed. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Orbit (Q)
open Descent (edge I)
open Stage (elt)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def predData := conj (transitive 20) (conj (succAt 20 120) (succAt 28 120))

/-- Equality of two predecessors, restricted to a transitive first one.
The inequality alternative would give a two-cycle in membership. -/
def predUnique : Rule predData (eq 28 20) := by
  let Γ := [neg (eq 28 20),predData]
  have h : Seq Γ predData := Seq.top.weak
  have a : Seq Γ (iff (mem 20 120) (le 20 20)) := h.second.first.inst 20 (by decide)
  have b : Seq Γ (iff (mem 28 120) (le 28 28)) := h.second.second.inst 28 (by decide)
  have c : Seq Γ (iff (mem 20 120) (le 20 28)) := h.second.second.inst 20 (by decide)
  have d : Seq Γ (iff (mem 28 120) (le 28 20)) := h.second.first.inst 28 (by decide)
  have u := c.first.mp (a.second.mp (Seq.intro (Seq.ax (.refl 20))))
  have v := d.first.mp (b.second.mp (Seq.intro (Seq.ax (.refl 28))))
  have t : Seq Γ (imp (mem 28 20) (all 2 (imp (mem 2 28) (mem 2 20)))) :=
    h.first.inst 28 (by decide)
  have m : Seq Γ (mem 28 20) := Seq.raa (v.weak.mp Seq.top) Seq.top.weak
  have n : Seq Γ (mem 20 28) := by
    have s : Seq (neg (mem 20 28)::Γ) (neg (eq 28 20)) := Seq.top.weak
    exact Seq.raa (Seq.ax (.refl 28)) (eqMove (u.weak.mp Seq.top) s rfl)
  have k : Seq Γ (imp (mem 20 28) (mem 20 20)) := (t.mp m).inst 20 (by decide)
  exact (Seq.raa (k.mp n) (Seq.mp.liftTree CriticalMove.noSelf)).intro.proof

def uniqueData := conj Orbit.indices LeftGraph.single
def singleLeft := all 120 (all 130 (all 131
  (imp (left 120 130) (imp (left 120 131) (eq 130 131)))))

private def stepAt (i x : Nat) := conj (succAt i 120) (edge Q i x)

private def sameStep : Rule uniqueData
    (imp (stepAt 20 130) (imp (stepAt 28 131) (eq 130 131))) := by
  let Γ := [stepAt 28 131,stepAt 20 130,uniqueData]
  have h : Seq Γ uniqueData := Seq.top.weak.weak
  have a : Seq Γ (stepAt 20 130) := Seq.top.weak
  have b : Seq Γ (stepAt 28 131) := Seq.top
  have i : Seq Γ (imp (edge Q 20 130) (Statement.inductiveAtZero.change 0 20)) :=
    (((Seq.mp.liftTree (Tree.generalize 13 OrbitClosure.natural)).inst 20 (by decide)).mp
      h.first).inst 130 (by decide)
  have t : Seq Γ (imp (Statement.inductiveAtZero.change 0 20) (transitive 20)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 20 (by decide)
  have e := (Seq.mp.liftTree predUnique).mp
    (Seq.pair (t.mp (i.mp a.second)) (Seq.pair a.first b.first))
  have q : Seq Γ (edge Q 20 131) := eqMove e b.second (by decide)
  have s : Seq Γ (imp (edge Q 20 130) (imp (edge Q 20 131) (eq 130 131))) :=
    ((h.second.inst 20 (by decide)).inst 130 (by decide)).inst 131 (by decide)
  exact ((s.mp a.second).mp q).intro.intro.intro.proof

private def cannotStep : Rule (vacuous 120) (neg (ex 150 (succAt 150 120))) := by
  let Γ := [ex 150 (succAt 150 120),vacuous 120]
  have z : Seq Γ (vacuous 120) := Seq.top.weak
  have m : Seq Γ (mem 120 120) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have s : Seq (succAt 150 120::Γ) (iff (mem 150 120) (le 150 150)) :=
      (Seq.top (p:=succAt 150 120)).inst 150 (by decide)
    exact Seq.boom (s.second.mp (Seq.intro (Seq.ax (.refl 150))))
      (z.weak.inst 150 (by decide))
  exact (Seq.deny m (z.inst 120 (by decide))).intro.proof

private def leftCtx := [left 120 131,left 120 130,uniqueData]

private def emptyCase : Seq leftCtx (imp (vacuous 120) (eq 130 131)) := by
  let Γ := vacuous 120::leftCtx
  have z : Seq Γ (vacuous 120) := Seq.top
  have n := (Seq.mp.liftTree cannotStep).mp z
  have a : Seq Γ (left 120 130) := Seq.top.weak.weak
  have b : Seq Γ (left 120 131) := Seq.top.weak
  have u : Seq Γ (conj (vacuous 120) (eq 130 I)) := by
    have s : Seq [stepAt 150 130] (stepAt 150 130) := Seq.top
    exact Seq.raa ((Seq.mp.liftTree (Stage.liftEx 150 s.first.intro.proof)).mp
      (a.weak.mp Seq.top)) n.weak
  have v : Seq Γ (conj (vacuous 120) (eq 131 I)) := by
    have s : Seq [stepAt 150 131] (stepAt 150 131) := Seq.top
    exact Seq.raa ((Seq.mp.liftTree (Stage.liftEx 150 s.first.intro.proof)).mp
      (b.weak.mp Seq.top)) n.weak
  have k : Seq (neg (eq 130 131)::Γ) (neg (eq I 131)) := eqMove u.second.weak (Seq.top (Γ:=Γ) (p:=neg (eq 130 131))) rfl
  exact (Seq.raa (Seq.ax (.refl I)) (eqMove v.second.weak k rfl)).intro

def leftUnique : Rule uniqueData singleLeft := by
  let Γ := neg (eq 130 131)::leftCtx
  have n : Seq Γ (neg (vacuous 120)) := Seq.deny (emptyCase.weak.weak.mp Seq.top) Seq.top.weak
  have a : Seq Γ (left 120 130) := Seq.top.weak.weak
  have b : Seq Γ (left 120 131) := Seq.top.weak
  have x : Seq Γ (ex 20 (stepAt 20 130)) :=
    Alpha.convert (a.mp (Seq.deny Seq.top.first n.weak)) (by decide)
  have y : Seq Γ (ex 28 (stepAt 28 131)) :=
    Alpha.convert (b.mp (Seq.deny Seq.top.first n.weak)) (by decide)
  have h : Seq Γ uniqueData := Seq.top.weak.weak.weak
  have f := (Seq.mp.liftTree sameStep).mp h
  have e : Seq Γ (eq 130 131) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    exact (f.weak.weak.mp Seq.top.weak).mp Seq.top
  have u := Seq.gen 131 (Seq.raa e Seq.top).intro.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 130 u (fresh (by decide))) (fresh (by decide))).intro.proof

def typedData := conj (elt I) LeftGraph.typed
def typedLeft := all 120 (all 130 (imp (left 120 130) (elt 130)))

def leftTyped : Rule typedData typedLeft := by
  let Γ := [neg (elt 130),left 120 130,typedData]
  have h : Seq Γ typedData := Seq.top.weak.weak
  have l : Seq Γ (left 120 130) := Seq.top.weak
  have n : Seq Γ (neg (elt 130)) := Seq.top
  have x : Seq Γ (neg (conj (vacuous 120) (eq 130 I))) :=
    Seq.deny h.first.weak (eqMove (Seq.top (Γ:=Γ) (p:=conj (vacuous 120) (eq 130 I))).second n.weak rfl)
  have t : Seq Γ (imp (edge Q 150 130) (elt 130)) :=
    (h.second.inst 150 (by decide)).inst 130 (by decide)
  have k := Seq.obtainEx (l.mp x) (t.weak.mp Seq.top.second) (fresh (by decide)) (by decide)
  have r := Seq.gen 130 (Seq.raa k n).intro (fresh (by decide))
  exact (Seq.gen 120 r (fresh (by decide))).intro.proof

end LTF.UD1
