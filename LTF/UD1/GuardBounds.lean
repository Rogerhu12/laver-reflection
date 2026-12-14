import LTF.UD1.Increment

/-! Ordinal side conditions for the threshold and the zero-cell test.
No extra assumptions on the translated power graphs are needed here. -/
namespace LTF.UD1.GuardBounds
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Descent (I)
open Stage (g)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def inc (a b : Nat) := all 121 (imp (mem 121 a) (mem 121 b))
private def nAt (a : Nat) := Statement.inductiveAtZero.change 0 a

private def monotone : Rule (nAt 71) (imp (le 72 71) (inc 72 71)) := by
  let Γ := [mem 121 72,le 72 71,nAt 71]
  have t : Seq Γ (imp (nAt 71) (transitive 71)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 71 (by decide)
  have u : Seq Γ (imp (mem 72 71) (all 2 (imp (mem 2 72) (mem 2 71)))) :=
    (t.mp Seq.top.weak.weak).inst 72 (by decide)
  have m : Seq Γ (mem 121 72) := Seq.top
  have s : Seq (mem 72 71::Γ) (imp (mem 121 72) (mem 121 71)) :=
    (u.weak.mp Seq.top).inst 121 (by decide)
  have n : Seq (neg (mem 121 71)::Γ) (neg (mem 72 71)) :=
    Seq.deny ((s.mp m.weak).intro.weak.weak.mp Seq.top) Seq.top.weak
  have l : Seq Γ (le 72 71) := Seq.top.weak
  have k : Seq (neg (mem 121 71)::Γ) (mem 121 71) := eqMove (l.weak.mp n) m.weak rfl
  exact (Seq.gen 121 (Seq.raa k Seq.top).intro (fresh (by decide))).intro.intro.proof

private def compose : Rule (conj (inc 72 71) (inc 71 70)) (inc 72 70) := by
  have h : Seq [conj (inc 72 71) (inc 71 70)] (conj (inc 72 71) (inc 71 70)) := Seq.top
  have t := Seq.intro (h.second.spec.weak.mp (h.first.spec.weak.mp Seq.top))
  exact (Seq.gen 121 t (fresh (by decide))).intro.proof

def column : Rule sized (all 121 (imp (mem 121 72) (mem 121 70))) := by
  have h : Seq [sized] sized := Seq.top
  have c := h.first.first.first
  have p : Seq [sized] (nAt 71) := Alpha.convert c.second.second.first.first (by decide)
  have d : Seq [sized] (nAt 70) := Alpha.convert c.second.first.first (by decide)
  have r : Seq [sized] (imp (nAt 70) (imp (le 71 70) (inc 71 70))) :=
    ((Seq.mp.liftTree (Tree.generalize 71 (Tree.generalize 72 monotone))).inst 70
      (by decide)).inst 71 (by decide)
  have x := ((Seq.mp.liftTree monotone).mp p).mp h.second.second.second
  have y := (r.mp d).mp c.second.second.second
  exact ((Seq.mp.liftTree compose).mp (Seq.pair x y)).intro.proof

def size : Rule sized (neg (mem 70 72)) := by
  have h : Seq [sized] (inc 72 70) := ⟨column⟩
  have s : Seq [sized] (imp (mem 70 72) (mem 70 70)) := h.inst 70 (by decide)
  have n : Seq [sized] (neg (mem 70 70)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 70 (by decide)
  exact (Seq.deny (s.weak.mp Seq.top) n.weak).intro.proof

private def bottom : Rule (pos 70) (imp zero (mem 125 70)) := by
  have h : Seq [pos 70] (pos 70) := Seq.top
  have w : Seq [pos 70] (imp zero (mem 125 70)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    apply Seq.intro
    let Γ := [zero,conj (vacuous 157) (mem 157 70),pos 70]
    have t : Seq Γ (imp (vacuous 157) (imp zero (eq 157 125))) :=
      ((Seq.mp.liftTree (Tree.generalize 8 (Tree.generalize 4 emptyUnique))).inst 157
        (by decide)).inst 125 (by decide)
    have u : Seq Γ (conj (vacuous 157) (mem 157 70)) := Seq.top.weak
    exact eqMove ((t.mp u.first).mp Seq.top) u.second rfl
  exact w.intro.proof

def outputZero : Rule sized (imp zero (mem 125 70)) := by
  have h : Seq [sized] sized := Seq.top
  exact ((Seq.mp.liftTree bottom).mp h.first.first.first.second.first.second.first).intro.proof

private def up : Rule length (imp one (le 124 70)) := by
  let Γ := [neg (le 124 70),one,length]
  have d : Seq Γ length := Seq.top.weak.weak
  have n : Seq Γ (nAt 70) := Alpha.convert d.first (by decide)
  have f : Seq Γ (imp (nAt 70) (OrbitCover.interval 70)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 70 (by decide)
  have r : Seq Γ (imp (mem 0 70) (imp (succAt 0 124) (le 124 70))) :=
    ((f.mp n).second.inst 0 (by decide)).inst 124 (by decide)
  have b : Seq Γ (imp (vacuous 0) (mem 0 70)) :=
    ((Seq.mp.liftTree (Tree.generalize 125 bottom)).inst 0 (by decide)).mp d.second.first
  have t : Seq Γ (all 0 (imp (vacuous 0) (neg (succAt 0 124)))) := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.deny ((r.weak.weak.mp (b.weak.weak.mp Seq.top.weak)).mp Seq.top) Seq.top.weak.weak
  exact (Seq.raa t Seq.top.weak).intro.intro.proof

def firstRow : Rule sized (imp one (mem 124 70)) := by
  let Γ := [neg (mem 124 70),one,sized]
  have h : Seq Γ sized := Seq.top.weak.weak
  have u : Seq Γ one := Seq.top.weak
  have c := h.first.first.first
  have d := c.first.first.first
  have o := d.second.second.second.first.first.second.second
  have r := ((Seq.mp.liftTree generatorAtOne).mp o).mp u
  have e := (((Seq.mp.liftTree up).mp c.second.first).mp u).mp
    (Seq.top : Seq Γ (neg (mem 124 70)))
  have v : Seq Γ (left 70 g) := eqMove e r (by decide)
  have s := (Seq.mp.liftTree leftUnique).mp (Seq.pair d.second.second.second.first.second.first
    c.first.first.second.first.first.second.second.first)
  have t : Seq Γ (imp (left 70 g) (imp (left 70 I) (eq g I))) :=
    ((s.inst 70 (by decide)).inst g (by decide)).inst I (by decide)
  have k := (t.mp v).mp c.second.first.second.second.first
  exact (Seq.raa k ((Seq.mp.liftTree RightPower.generator).mp d)).intro.intro.proof

end LTF.UD1.GuardBounds
