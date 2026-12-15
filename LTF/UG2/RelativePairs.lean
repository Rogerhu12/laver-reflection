import LTF.C.Endpoint
import LTF.C.Lift
import LTF.UG2.Relativize
import LTF.U1.Adjunction

/-! Absoluteness of Kuratowski pairs. The internal witnesses for a
positive pair test belong to the external pair itself. Transitivity
puts both witnesses in the relativizing set. -/
namespace LTF.UG2.RelativePairs
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Junk (clearSlots)
open Relativize (rel)
open Restriction (unordered)
set_option maxRecDepth 8192

variable {Γ : List Formula} {p q : Formula} {i : Nat}

private def relEx (j : Nat) (s : Formula) := neg (all j (imp (mem j 101) (neg s)))

private def existsIn (h : Seq Γ (mem i 101)) (k : Seq Γ p) : Seq Γ (relEx i p) := by
  have v : Seq (all i (imp (mem i 101) (neg p))::Γ) (all i (imp (mem i 101) (neg p))) :=
    Seq.top
  exact Seq.deny k.weak (v.spec.mp h.weak)

private def eliminate (h : Seq Γ (relEx i p)) : Seq Γ (ex i (conj (mem i 101) p)) := by
  let n := all i (neg (conj (mem i 101) p))
  have f : Fresh i [n] := by simp [n,Fresh,occurs]
  have m : Seq [n] n := Seq.top
  have b : Seq [n] (imp (mem i 101) (neg p)) :=
    Seq.intro (Seq.deny (Seq.pair Seq.top.weak Seq.top) m.spec.weak.weak)
  have v := Seq.gen i b f
  exact Seq.deny ((Seq.mp.liftTree v.intro.proof).mp Seq.top) h.weak

private def restrict (j : Nat) (s : Formula) :
    Rule (all j s) (all j (imp (mem j 101) s)) := by
  have d : Seq [all j s] (all j s) := Seq.top
  exact (Seq.gen j (Seq.intro d.spec.weak) (by simp [Fresh,occurs])).intro.proof

private def unrestrict (d : Seq Γ (imp p (mem i 101))) (e : Seq Γ (imp q (mem i 101)))
    (h : Seq Γ (imp (mem i 101) (iff p q))) : Seq Γ (iff p q) :=
  Seq.pair (Seq.intro ((h.weak.mp (d.weak.mp Seq.top)).first.mp Seq.top))
    (Seq.intro ((h.weak.mp (e.weak.mp Seq.top)).second.mp Seq.top))

private def once := singleton 8 15 10
private def twice := unordered 9 15 16 11
private def outer := unordered 100 8 9 12
private def inside := conj twice outer
private def body := conj once (ex 9 inside)
private def small := conj (rel 101 twice) (rel 101 outer)
private def smallBody := conj (rel 101 once) (relEx 9 small)

private def singleTest := conj (Endpoint.trans 101) (conj (mem 8 101) (mem 15 101))

def single : Rule singleTest (iff once (rel 101 once)) := by
  let Δ := [rel 101 once,singleTest]
  have f : Seq Δ singleTest := Seq.top.weak
  have t : Seq Δ (imp (mem 8 101) (all 41 (imp (mem 41 8) (mem 41 101)))) :=
    f.first.inst 8 (by decide +kernel)
  have a : Seq Δ (imp (mem 10 8) (mem 10 101)) := (t.mp f.second.first).inst 10 (by decide +kernel)
  have b : Seq Δ (imp (eq 10 15) (mem 10 101)) := by
    have e : Seq (eq 10 15::Δ) (eq 10 15) := Seq.top
    exact Seq.intro (Seq.raa f.second.second.weak.weak
      (eqMove e.weak (Seq.top : Seq (neg (mem 10 101)::eq 10 15::Δ) (neg (mem 10 101))) rfl))
  have u : Seq Δ (all 10 (imp (mem 10 101) (iff (mem 10 8) (eq 10 15)))) := Seq.top
  have v := Seq.gen 10 (unrestrict a b u.spec) (clearSlots (by decide +kernel))
  have r : Seq [singleTest] (imp once (rel 101 once)) :=
    Seq.mp.liftTree (restrict 10 (iff (mem 10 8) (eq 10 15)))
  exact (Seq.pair r v.intro).intro.proof

private def pairTest (z a b : Nat) := conj (Endpoint.trans 101)
  (conj (mem z 101) (conj (mem a 101) (mem b 101)))
private def someEq := imp (neg (eq 11 15)) (eq 11 16)

def double : Rule (pairTest 9 15 16) (iff twice (rel 101 twice)) := by
  let Δ := [rel 101 twice,pairTest 9 15 16]
  have f : Seq Δ (pairTest 9 15 16) := Seq.top.weak
  have t : Seq Δ (imp (mem 9 101) (all 41 (imp (mem 41 9) (mem 41 101)))) :=
    f.first.inst 9 (by decide +kernel)
  have a : Seq Δ (imp (mem 11 9) (mem 11 101)) := (t.mp f.second.first).inst 11 (by decide +kernel)
  have b : Seq Δ (imp someEq (mem 11 101)) := by
    let Ω := neg (mem 11 101)::someEq::Δ
    have n : Seq Ω (neg (mem 11 101)) := Seq.top
    have k : Seq Ω someEq := Seq.top.weak
    have e : Seq Ω (neg (eq 11 15)) := by
      have z : Seq (eq 11 15::Ω) (eq 11 15) := Seq.top
      exact Seq.deny f.second.second.first.weak.weak.weak (eqMove z n.weak rfl)
    exact Seq.intro (Seq.raa f.second.second.second.weak.weak (eqMove (k.mp e) n rfl))
  have u : Seq Δ (all 11 (imp (mem 11 101) (iff (mem 11 9) someEq))) := Seq.top
  have v := Seq.gen 11 (unrestrict a b u.spec) (clearSlots (by decide +kernel))
  have r : Seq [pairTest 9 15 16] (imp twice (rel 101 twice)) :=
    Seq.mp.liftTree (restrict 11 (iff (mem 11 9) someEq))
  exact (Seq.pair r v.intro).intro.proof

private def outside : Rule (pairTest 100 8 9) (iff outer (rel 101 outer)) := by
  have h := Tree.generalize 9 (Tree.generalize 15 (Tree.generalize 16 double))
  have z : Seq [] (imp (pairTest 100 8 9)
      (iff (unordered 100 8 9 11) (rel 101 (unordered 100 8 9 11)))) :=
    (((Seq.mp.liftTree h).inst 100 (by decide +kernel)).inst 8 (by decide +kernel)).inst 9 (by decide +kernel)
  exact (Alpha.convert z (q := imp (pairTest 100 8 9) (iff outer (rel 101 outer)))
    (by decide +kernel)).proof

private def given := conj (Endpoint.trans 101) (conj (mem 100 101) (Height.inSquare 101))
private def law := conj (iff once (rel 101 once)) (conj (iff twice (rel 101 twice))
  (iff outer (rel 101 outer)))

private def reduce (h : Seq Γ given) (a : Seq Γ (mem 8 101)) (b : Seq Γ (mem 9 101)) :
    Seq Γ law :=
  Seq.pair ((Seq.mp.liftTree single).mp (Seq.pair h.first (Seq.pair a h.second.second.first)))
    (Seq.pair ((Seq.mp.liftTree double).mp (Seq.pair h.first (Seq.pair b h.second.second)))
      ((Seq.mp.liftTree outside).mp (Seq.pair h.first (Seq.pair h.second.first (Seq.pair a b)))))

private def pair := Lift.ordered 100 15 16

private def forward : Seq [pair,given] (relEx 8 smallBody) := by
  have h : Seq [pair,given] given := Seq.top.weak
  apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
  have m : Seq [body,pair,given] body := Seq.top
  apply Seq.obtainEx m.second _ (clearSlots (by decide +kernel)) (by decide +kernel)
  let Δ := [inside,body,pair,given]
  have p : Seq Δ inside := Seq.top
  have v : Seq Δ (imp (mem 100 101) (all 41 (imp (mem 41 100) (mem 41 101)))) :=
    h.first.weak.weak.inst 100 (by decide +kernel)
  have w := v.mp h.second.first.weak.weak
  have x : Seq Δ (imp (mem 8 100) (mem 8 101)) := w.inst 8 (by decide +kernel)
  have y : Seq Δ (imp (mem 9 100) (mem 9 101)) := w.inst 9 (by decide +kernel)
  have l : Seq Δ (iff (mem 8 100) (imp (neg (eq 8 8)) (eq 8 9))) :=
    p.second.inst 8 (by decide +kernel)
  have r : Seq Δ (iff (mem 9 100) (imp (neg (eq 9 8)) (eq 9 9))) :=
    p.second.inst 9 (by decide +kernel)
  have a := x.mp (l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 8)) Seq.top)))
  have b := y.mp (r.second.mp (Seq.intro (Seq.ax (.refl 9))))
  have k := reduce h.weak.weak a b
  exact existsIn a (Seq.pair (k.first.first.mp m.first.weak)
    (existsIn b (Seq.pair (k.second.first.first.mp p.first) (k.second.second.first.mp p.second))))

private def backward : Seq [relEx 8 smallBody,given] pair := by
  let Γ := [relEx 8 smallBody,given]
  have h : Seq Γ given := Seq.top.weak
  have z : Seq Γ (relEx 8 smallBody) := Seq.top
  apply Seq.obtainEx (eliminate z) _ (clearSlots (by decide +kernel)) (by decide +kernel)
  have a : Seq (conj (mem 8 101) smallBody::Γ) (conj (mem 8 101) smallBody) := Seq.top
  apply Seq.obtainEx (eliminate a.second.second) _ (clearSlots (by decide +kernel)) (by decide +kernel)
  let Δ := conj (mem 9 101) small::conj (mem 8 101) smallBody::Γ
  have b : Seq Δ (conj (mem 9 101) small) := Seq.top
  have k := reduce h.weak.weak a.first.weak b.first
  exact Seq.witness 8 (Seq.pair (k.first.second.mp a.second.first.weak)
    (Seq.witness 9 (Seq.pair (k.second.first.second.mp b.second.first)
      (k.second.second.second.mp b.second.second))))

def visible : Rule (conj (Endpoint.trans 101) (conj (mem 100 101) (Height.inSquare 101)))
    (iff (Lift.ordered 100 15 16) (rel 101 (Lift.ordered 100 15 16))) :=
  (Seq.pair forward.intro backward.intro).intro.proof

end LTF.UG2.RelativePairs
