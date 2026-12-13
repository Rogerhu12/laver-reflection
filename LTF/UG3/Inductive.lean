import LTF.UG3.EdgeTest
import LTF.C.Induction

/-! Guard the successor step by the actual natural numbers. For
    relativizing induction it suffices that all natural numbers lie
    in the transitive set. No general successor closure is assumed. -/
namespace LTF.UG3.Natural
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Inward (ambient space either byEq boundIff)
open Induction (natBase natStep)
open Relativize (Same rel)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs i) = true) : Fresh i Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

def natAt (n : Nat) := Statement.inductiveAtZero.change 0 n
def closed (r : Nat) := all 0 (imp Statement.inductiveAtZero (mem 0 r))
def base := Induction.base (mem 0 3)
def step := Induction.step (mem 0 3)
def zero := all 7 (neg (mem 7 4))
def hypotheses := conj (ambient 200) (closed 200)

def empty : Rule (ambient 200) (imp (mem 4 200) (iff zero (rel 200 zero))) := by
  let Γ := [mem 4 200,ambient 200]
  have h : Seq Γ (ambient 200) := Seq.top.weak
  have u := space h.first h.second (by decide) (by decide) (by decide) (by decide)
  have f : Fresh 7 Γ := fresh (by decide)
  have t : Seq Γ (Relativize.cover 200 7 (neg (mem 7 4))) := by
    let p := Relativize.inside 200 7 (neg (mem 7 4))
    have k : Seq (p::Γ) p := Seq.top
    have a : Seq (p::Γ) (imp (mem 7 4) (mem 7 200)) := (u.down Seq.top).weak
    have m : Seq (p::Γ) (neg (mem 7 4)) := Seq.deny Seq.top
      (k.spec.weak.mp (a.weak.mp Seq.top))
    exact (Seq.gen 7 m (fresh (by decide))).intro
  have z : Same Γ 200 zero := Relativize.universal (Relativize.same _) t f
  exact z.intro.intro.proof

def successor : Rule (ambient 200) (imp (mem 4 200) (imp (mem 5 200)
    (iff (succAt 4 5) (rel 200 (succAt 4 5))))) := by
  let Γ := [mem 5 200,mem 4 200,ambient 200]
  have h : Seq Γ (ambient 200) := Seq.top.weak.weak
  have u := space h.first h.second (by decide) (by decide) (by decide) (by decide)
  have f : Fresh 7 Γ := fresh (by decide)
  have a : Seq Γ (imp (mem 7 5) (mem 7 200)) := u.down Seq.top
  have b : Seq Γ (imp (mem 7 4) (mem 7 200)) := u.down Seq.top.weak
  have c : Seq Γ (imp (eq 7 4) (mem 7 200)) := byEq Seq.top.weak (by decide)
  have x : Same Γ 200 (succAt 4 5) :=
    Relativize.universal (Relativize.same _) (boundIff a (either b c) f) f
  exact x.intro.intro.intro.proof

def recoverZero : Rule hypotheses (imp (rel 200 base) base) := by
  let Γ := [zero,rel 200 base,hypotheses]
  have h : Seq Γ hypotheses := Seq.top.weak.weak
  have k : Seq Γ (rel 200 base) := Seq.top.weak
  have n : Seq Γ (natAt 4) := (Seq.mp.liftTree natBase).spec.mp Seq.top
  have t : Seq Γ (imp (natAt 4) (mem 4 200)) := h.second.inst 4 (by decide)
  have d := t.mp n
  have w := (((Seq.mp.liftTree empty).mp h.first).mp d).first.mp Seq.top
  exact (Seq.gen 4 ((k.spec.mp d).mp w).intro (fresh (by decide))).intro.intro.proof

def recoverStep : Rule hypotheses (imp (rel 200 step) (Induction.onNaturals (mem 0 3))) := by
  let Γ := [succAt 4 5,mem 4 3,natAt 4,rel 200 step,hypotheses]
  have h : Seq Γ hypotheses := Seq.top.weak.weak.weak.weak
  have m : Seq Γ (rel 200 step) := Seq.top.weak.weak.weak
  have n : Seq Γ (natAt 4) := Seq.top.weak.weak
  have b : Seq Γ (natAt 5) := ((Seq.mp.liftTree natStep).spec.mp n).spec.mp Seq.top
  have t : Seq Γ (imp (natAt 4) (mem 4 200)) := h.second.inst 4 (by decide)
  have k : Seq Γ (imp (natAt 5) (mem 5 200)) := h.second.inst 5 (by decide)
  have a := t.mp n
  have d := k.mp b
  have w := ((((Seq.mp.liftTree successor).mp h.first).mp a).mp d).first.mp Seq.top
  have y := (((m.spec.mp a).mp Seq.top.weak).spec.mp d).mp w
  have z := Seq.gen 5 y.intro (fresh (by decide))
  exact (Seq.gen 4 z.intro.intro (fresh (by decide))).intro.intro.proof

def restrict : Rule hypotheses (imp (natAt 6) (rel 200 (natAt 6))) := by
  let Γ := [rel 200 step,rel 200 base,mem 3 200,natAt 6,hypotheses]
  have h : Seq Γ hypotheses := Seq.top.weak.weak.weak.weak
  have b := ((Seq.mp.liftTree recoverZero).mp h).mp Seq.top.weak
  have s := ((Seq.mp.liftTree recoverStep).mp h).mp Seq.top
  have k := ((Seq.mp.liftTree (Induction.guardedProof (mem 0 3)
    (by constructor <;> decide))).mp b).mp s
  have d : Seq Γ (imp (natAt 6) (mem 6 3)) := k.inst 6 (by decide)
  exact (Seq.gen 3 (d.mp Seq.top.weak.weak.weak).intro.intro.intro
    (fresh (by decide))).intro.intro.proof

end LTF.UG3.Natural
