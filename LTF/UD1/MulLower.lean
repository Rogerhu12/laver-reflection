import LTF.UD1.MulOrder
import LTF.UD1.GraphStep

/-! A positive multiplicand forces the i-th value in the very same
history to dominate i. At a successor, the previous value is strictly
below the current one by the earlier-entry comparison. -/
set_option maxRecDepth 8192

namespace LTF.UD1.MulLower
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh)
open GraphStep (castSeq)
open MulOrder (slot point estimate inputs)

private def test (i : Fin 164) := imp (le i.val 141) (all 150
  (imp (slot i 150) (le i.val 150)))
private def data := conj (pos 140) inputs

private def base : Rule data (Induction.base (test 0)) := by
  let Γ := [slot 4 150,le 4 141,vacuous 4,data]
  have h : Seq Γ data := Seq.top.weak.weak.weak
  have z : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have p := (Seq.mp.liftTree MulOrder.projectPath).mp h.second
  have v := (p.second.first.spec.mp z).spec.mp (Seq.top : Seq Γ (slot 4 150))
  have e : Seq Γ (imp (vacuous 150) (imp (vacuous 4) (eq 150 4))) :=
    ((Seq.mp.liftTree Iteration.empties).inst 150 (by decide +kernel)).spec
  have r : Seq Γ (imp (eq 150 4) (eq 4 150)) :=
    ((Seq.mp.liftTree Iteration.reverseEq).inst 150 (by decide +kernel)).inst 4 (by decide +kernel)
  have t : Seq Γ (le 4 150) := Seq.intro (r.mp ((e.mp v).mp z)).weak
  have a := Seq.gen 150 t.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 a.intro.intro (fresh (by decide +kernel))).intro.proof

private def facts := conj (N 150) (conj (succAt 4 5) (conj (le 4 162) (mem 162 150)))

private def advance : Rule facts (le 5 150) := by
  have h : Seq [facts] facts := Seq.top
  have p : Seq [facts] (imp (N 150) (OrbitCover.interval 150)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 150 (by decide +kernel)
  have f : Seq [facts] (imp (mem 4 150) (imp (succAt 4 5) (le 5 150))) :=
    ((p.mp h.first).second.inst 4 (by decide +kernel)).inst 5 (by decide +kernel)
  have u : Seq [facts] (imp (N 150) (transitive 150)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 150 (by decide +kernel)
  have w : Seq [facts] (imp (mem 162 150) (all 2 (imp (mem 2 162) (mem 2 150)))) :=
    (u.mp h.first).inst 162 (by decide +kernel)
  have m := h.second.second.second
  have a : Seq [facts] (imp (mem 4 162) (mem 4 150)) := (w.mp m).inst 4 (by decide +kernel)
  have n : Seq [neg (mem 4 150),facts] (neg (mem 4 162)) :=
    Seq.deny (a.weak.weak.mp Seq.top) Seq.top.weak
  have y : Seq [neg (mem 4 150),facts] (neg (mem 162 150)) :=
    eqMove (h.second.second.first.weak.mp n) Seq.top rfl
  have k : Seq [facts] (mem 4 150) := Seq.raa m.weak y
  exact ((f.mp k).mp h.second.first).intro.proof

private def ctx := [slot 5 150,le 5 141,succAt 4 5,test 4,N 4,data]

private def current : Seq ctx (estimate 5 150) := by
  have h : Seq ctx data := Seq.top.weak.weak.weak.weak.weak
  have s : Seq ctx (succAt 4 5) := Seq.top.weak.weak
  have x : Seq ctx (N 4) := Seq.top.weak.weak.weak.weak
  have y := ((Seq.mp.liftTree Iteration.succNat).spec.mp x).spec.mp s
  have p : Seq ctx (imp (N 5) (imp (le 5 141)
      (all 150 (imp (slot 5 150) (estimate 5 150))))) :=
    castSeq (((Seq.mp.liftTree MulOrder.along).mp h.second).inst 5 (by decide +kernel)) (by decide +kernel)
  exact ((p.mp y).mp Seq.top.weak).spec.mp Seq.top

private def step : Rule data (Induction.onNaturals (test 0)) := by
  have h : Seq ctx data := Seq.top.weak.weak.weak.weak.weak
  have s : Seq ctx (succAt 4 5) := Seq.top.weak.weak
  have i : Seq ctx (test 4) := Seq.top.weak.weak.weak
  have r := (Seq.mp.liftTree MulOrder.lowerIndex).mp
    (Seq.pair h.second.first (Seq.pair (Seq.top.weak : Seq ctx (le 5 141)) s))
  have a : Seq ctx (le 4 141) := Seq.intro (Seq.boom r.weak Seq.top)
  have w : Seq ctx (imp (le 4 141) (ex 162 (point 4))) :=
    h.second.second.second.first.inst 4 (by decide +kernel)
  have b : Seq ctx (imp (slot 4 162) (le 4 162)) := (i.mp a).inst 162 (by decide +kernel)
  have y : Seq ctx (imp (mem 4 5) (all 146 (imp (slot 4 146) (MulOrder.grows 146 150)))) :=
    castSeq (current.second.inst 4 (by decide +kernel)) (by decide +kernel)
  have m : Seq ctx (iff (mem 4 5) (le 4 4)) := s.inst 4 (by decide +kernel)
  have q : Seq ctx (imp (slot 4 162) (MulOrder.grows 162 150)) :=
    (y.mp (m.second.mp (Seq.intro (Seq.ax (.refl 4))))).inst 162 (by decide +kernel)
  have d : Seq ctx (le 5 150) := by
    apply Seq.obtainEx (w.mp a) _ (fresh (by decide +kernel)) (by decide +kernel)
    have t : Seq (point 4::ctx) (point 4) := Seq.top
    have u : Rule (OpenB.read (B.ArithGraph.entry (160 : Fin 163) 4 162)) (slot 4 162) :=
      Alpha.sound 140 _ _ (by decide +kernel)
    have p : Seq (point 4::ctx) (slot 4 162) := (Seq.mp.liftTree u).mp t.first
    have v := (q.weak.mp p).second.mp h.first.weak
    exact (Seq.mp.liftTree advance).mp (Seq.pair current.first.weak
      (Seq.pair s.weak (Seq.pair (b.weak.mp p) v)))
  have l := Seq.gen 150 d.intro (fresh (by decide +kernel))
  have v := Seq.gen 5 l.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 v.intro.intro (fresh (by decide +kernel))).intro.proof

private def result : Rule data (le 141 142) := by
  have h : Seq [data] data := Seq.top
  have c := Induction.guardedProof (test 0) ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have r := ((Seq.mp.liftTree c).mp ((Seq.mp.liftTree base).mp h)).mp ((Seq.mp.liftTree step).mp h)
  have p : Seq [data] (imp (N 141) (test 141)) := castSeq (r.inst 141 (by decide +kernel)) (by decide +kernel)
  have v : Seq [data] (imp (slot 141 142) (le 141 142)) :=
    ((p.mp h.second.first).mp (Seq.intro (Seq.ax (.refl 141)))).inst 142 (by decide +kernel)
  have t := (Seq.mp.liftTree MulOrder.projectPath).mp h.second
  exact (v.mp t.second.second.second).intro.proof

def derive : Rule (conj (pos 140) MulOrder.graph) (le 141 142) := by
  let H := conj (pos 140) MulOrder.graph
  have h : Seq [H] H := Seq.top
  have n : Seq [H] (N 141) := Alpha.convert h.second.second.first (by decide +kernel)
  have d : Seq [H] (le 141 142) := by
    apply Seq.obtainEx h.second.second.second _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree result).mp (Seq.pair h.first.weak (Seq.pair n.weak Seq.top))
  exact d.intro.proof

#print axioms derive
end LTF.UD1.MulLower
