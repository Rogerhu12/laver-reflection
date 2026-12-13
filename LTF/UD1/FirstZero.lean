import LTF.U1.Readout
import LTF.C.Growth

/-! D04. The first positive return in the row of g excludes every
positive column strictly below the threshold, even at equality of bounds. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Descent (edge I)
open Stage (g mul)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

/-- The predecessor is an actual member, including when it is empty. -/
def predecessorMem : Rule (succAt 150 124) (mem 150 124) := by
  have s : Seq [succAt 150 124] (succAt 150 124) := Seq.top
  have h : Seq [succAt 150 124] (iff (mem 150 124)
      (imp (neg (mem 150 150)) (eq 150 150))) := s.inst 150 (by decide)
  exact (h.second.mp (Seq.intro (Seq.ax (.refl 150)))).intro.proof

private def firstPositive : Rule one (neg (vacuous 124)) := by
  have z : Seq [vacuous 124,one] (neg (mem 0 124)) :=
    (Seq.top (p:=vacuous 124)).inst 0 (by decide)
  have a : Seq [vacuous 124,one] (all 0 (imp (vacuous 0) (neg (succAt 0 124)))) := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    let Γ := [succAt 0 124,vacuous 0,vacuous 124,one]
    have t : Seq Γ (iff (mem 0 124) (imp (neg (mem 0 0)) (eq 0 0))) :=
      (Seq.top (p:=succAt 0 124)).inst 0 (by decide)
    exact Seq.deny (t.second.mp (Seq.intro (Seq.ax (.refl 0)))) z.weak.weak
  exact (Seq.deny a Seq.top.weak).intro.proof

private def firstPred : Rule one (imp (succAt 150 124) (vacuous 150)) := by
  let Δ := [neg (vacuous 150),succAt 150 124,one]
  have m : Seq Δ (mem 150 124) := (Seq.mp.liftTree predecessorMem).mp Seq.top.weak
  have a : Seq Δ (all 0 (imp (vacuous 0) (neg (succAt 0 124)))) := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    let Γ := succAt 0 124::vacuous 0::Δ
    have t : Seq Γ (iff (mem 150 124) (imp (neg (mem 150 0)) (eq 150 0))) :=
      (Seq.top (p:=succAt 0 124)).inst 150 (by decide)
    have z : Seq Γ (vacuous 0) := Seq.top.weak
    have e := (t.first.mp m.weak.weak).mp (z.inst 150 (by decide))
    have k : Seq Γ (neg (vacuous 150)) := Seq.top.weak.weak
    exact Seq.deny z (eqMove e k (by decide))
  exact (Seq.raa a Seq.top.weak.weak).intro.intro.proof

/-- Read E(1) at the generator using only the Q part of the origin. -/
def atOne : Rule Stage.origin (imp one (imp (left 124 130) (eq 130 g))) := by
  let Γ := [left 124 130,one,Stage.origin]
  have h : Seq Γ (left 124 130) := Seq.top
  have u : Seq Γ one := Seq.top.weak
  have n := (Seq.mp.liftTree firstPositive).mp u
  have a := h.mp (Seq.deny Seq.top.first n.weak)
  have d : Seq Γ (eq 130 g) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    let Δ := conj (succAt 150 124) (edge Orbit.Q 150 130)::Γ
    have o : Seq Δ Stage.origin := Seq.top.weak.weak.weak
    have s : Seq Δ (imp (vacuous 150)
        (conj (edge Orbit.Q 150 g) (conj (all 15 (imp (edge Orbit.Q 150 15) (eq 15 g)))
          (all 15 (imp (edge Right.P 150 15) (eq 15 g)))))) := o.inst 150 (by decide)
    have z := ((Seq.mp.liftTree firstPred).mp u.weak).mp (Seq.top (Γ:=Γ)
      (p:=conj (succAt 150 124) (edge Orbit.Q 150 130))).first
    have r : Seq Δ (imp (edge Orbit.Q 150 130) (eq 130 g)) :=
      (s.mp z).second.first.inst 130 (by decide)
    exact r.mp Seq.top.second
  exact d.intro.intro.intro.proof

def atZero : Rule zero (imp (left 125 132) (eq 132 I)) := by
  let Γ := [neg (eq 132 I),left 125 132,zero]
  have h : Seq Γ (left 125 132) := Seq.top.weak
  have d : Seq Γ (eq 132 I) := by
    apply Seq.obtainEx (h.mp (Seq.deny Seq.top.second Seq.top.weak)) _
      (fresh (by decide)) (by decide)
    let Δ := conj (succAt 150 125) (edge Orbit.Q 150 132)::Γ
    have q : Seq Δ (succAt 150 125) := Seq.top.first
    have p : Seq Δ (iff (mem 150 125) (imp (neg (mem 150 150)) (eq 150 150))) :=
      q.inst 150 (by decide)
    have z : Seq Δ zero := Seq.top.weak.weak.weak
    exact Seq.boom (p.second.mp (Seq.intro (Seq.ax (.refl 150)))) (z.inst 150 (by decide))
  exact (Seq.raa d Seq.top).intro.intro.proof

private def rowEntry := conj (left 124 130) (conj (left 121 131)
  (conj (left 125 132) (mul 130 131 132)))
private def rowData := conj Stage.origin (conj one zero)

private def readEntry : Rule rowData (imp rowEntry (rowHit 121)) := by
  let Γ := [rowEntry,rowData]
  have h : Seq Γ rowEntry := Seq.top
  have d : Seq Γ rowData := Seq.top.weak
  have a := (((Seq.mp.liftTree atOne).mp d.first).mp d.second.first).mp h.first
  have b := ((Seq.mp.liftTree atZero).mp d.second.second).mp h.second.second.first
  have m : Seq Γ (mul g 131 132) := eqMove a h.second.second.second (by decide)
  have e : Seq Γ (mul g 131 I) := eqMove b m (by decide)
  have r : Seq Γ (rowHit 121) := by
    apply Seq.deny (Seq.pair h.second.first e).weak
    let t := all 152 (neg (conj (left 121 152) (mul g 152 I)))
    exact (Seq.top : Seq (t::Γ) t).inst 131 (by decide)
  exact r.intro.intro.proof

def toRowHit : Rule rowData (imp (represents 124 121 125) (rowHit 121)) := by
  have r : Seq [rowEntry,rowData] (rowHit 121) := ⟨readEntry⟩
  have a := OpenB.hide 132 r (fresh (by decide)) (by decide)
  have b := OpenB.hide 131 a (fresh (by decide)) (by decide)
  exact (OpenB.hide 130 b (fresh (by decide)) (by decide)).intro.intro.proof

private def inPeriod : Rule period (imp (le 72 71) (imp (mem 121 72) (mem 121 71))) := by
  let Γ := [mem 121 72,le 72 71,period]
  have h : Seq Γ period := Seq.top.weak.weak
  have u : Seq Γ (imp (Statement.inductiveAtZero.change 0 71) (transitive 71)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 71 (by decide)
  have n : Seq Γ (Statement.inductiveAtZero.change 0 71) := Alpha.convert h.first (by decide)
  have t : Seq Γ (imp (mem 72 71) (all 2 (imp (mem 2 72) (mem 2 71)))) :=
    (u.mp n).inst 72 (by decide)
  have m : Seq Γ (mem 121 72) := Seq.top
  have a : Seq (mem 72 71::Γ) (imp (mem 121 72) (mem 121 71)) :=
    (t.weak.mp Seq.top).inst 121 (by decide)
  have k : Seq (neg (mem 121 71)::Γ) (neg (mem 72 71)) :=
    Seq.deny ((a.intro.weak.weak.mp Seq.top).mp m.weak.weak) Seq.top.weak
  have l : Seq Γ (le 72 71) := Seq.top.weak
  have b : Seq (neg (mem 121 71)::Γ) (mem 121 71) := eqMove (l.weak.mp k) m.weak rfl
  exact (Seq.raa b Seq.top).intro.intro.intro.proof

private def smallData := conj Stage.origin (conj period (le 72 71))

private def exclude : Rule smallData safeRow := by
  have d : Seq [smallData] safeRow := by
    apply Seq.gen 124 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 125 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 121 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    let Γ := [pos 121,mem 121 72,zero,one,smallData]
    have h : Seq Γ smallData := Seq.top.weak.weak.weak.weak
    have a := (((Seq.mp.liftTree inPeriod).mp h.second.first).mp h.second.second).mp
      (Seq.top.weak : Seq Γ (mem 121 72))
    have r : Seq Γ (imp (mem 121 71) (imp (pos 121) (neg (rowHit 121)))) :=
      h.second.first.second.second.second.inst 121 (by decide)
    have k : Seq Γ rowData := Seq.pair h.first (Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak)
    have v := (Seq.mp.liftTree toRowHit).mp k
    exact Seq.deny (v.weak.mp Seq.top) ((r.mp a).mp Seq.top).weak
  exact d.intro.proof

/-- D04. No assumption about a code, uniqueness or a decoding algorithm. -/
def noZero : Rule sized safeRow := by
  have h : Seq [sized] sized := Seq.top
  have c : Seq [sized] counted := h.first.first.first
  have r : Seq [sized] Reduction.data := c.first.first.first
  have o : Seq [sized] Stage.origin := r.second.second.second.first.first.second.second
  have d := Seq.pair o (Seq.pair c.second.second.first h.second.second.second)
  exact ((Seq.mp.liftTree exclude).mp d).intro.proof

#print axioms noZero
end LTF.UD1
