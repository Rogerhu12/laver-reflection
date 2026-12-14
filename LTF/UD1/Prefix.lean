import LTF.U1.Readout

/-! Enumerating the entire initial interval of a natural, endpoints included. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Descent (edge I)
open Orbit (Q)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def enumerated (i : Nat) := ex 130 (left i 130)
def interval (d : Nat) := all 120 (imp (le 120 d) (enumerated 120))

private def base : Tree (Induction.base (interval 0)) := by
  let Γ := [neg (enumerated 120),le 120 4,vacuous 4]
  have z : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have u : Seq Γ (le 120 4) := Seq.top.weak
  have n : Seq Γ (neg (enumerated 120)) := Seq.top
  have l : Seq Γ (left 4 I) :=
    Seq.intro (Seq.boom (Seq.pair z.weak (Seq.ax (.refl I))) Seq.top)
  have e : Seq Γ (enumerated 4) := by
    apply Seq.deny l.weak
    let t := all 130 (neg (left 4 130))
    exact (Seq.top : Seq (t::Γ) t).inst I (by decide)
  have k : Seq Γ (neg (enumerated 4)) := eqMove (u.mp (z.inst 120 (by decide))) n (by decide)
  have w := Seq.gen 120 (Seq.raa e k).intro (fresh (by decide))
  exact Tree.generalize 4 w.intro.proof

private def stepCtx := [succAt 4 5,interval 4,inductiveAtZero.change 0 4,Orbit.indices]

private def last : Seq stepCtx (enumerated 5) := by
  have h : Seq stepCtx Orbit.indices := Seq.top.weak.weak.weak
  have n : Seq stepCtx (inductiveAtZero.change 0 4) := Seq.top.weak.weak
  have r : Seq stepCtx (iff (inductiveAtZero.change 0 4) (ex 3 (edge Q 4 3))) :=
    h.inst 4 (by decide)
  apply Seq.obtainEx (r.first.mp n) _ (fresh (by decide)) (by decide)
  let Γ := edge Q 4 3::stepCtx
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have m : Seq Γ (edge Q 4 3) := Seq.top
  have l : Seq Γ (left 5 3) := by
    have d : Seq Γ (ex 150 (conj (succAt 150 5) (edge Q 150 3))) := by
      apply Seq.deny (Seq.pair s m).weak
      let t := all 150 (neg (conj (succAt 150 5) (edge Q 150 3)))
      exact (Seq.top : Seq (t::Γ) t).inst 4 (by decide)
    exact d.weak.intro
  apply Seq.deny l.weak
  let t := all 130 (neg (left 5 130))
  exact (Seq.top : Seq (t::Γ) t).inst 3 (by decide)

private def step : Rule Orbit.indices (Induction.onNaturals (interval 0)) := by
  let Γ := neg (enumerated 120)::le 120 5::stepCtx
  have s : Seq Γ (succAt 4 5) := Seq.top.weak.weak
  have u : Seq Γ (iff (mem 120 5) (le 120 4)) := s.inst 120 (by decide)
  have l : Seq Γ (le 120 5) := Seq.top.weak
  have n : Seq Γ (neg (enumerated 120)) := Seq.top
  have i : Seq Γ (interval 4) := Seq.top.weak.weak.weak
  have b : Seq Γ (neg (mem 120 5)) :=
    Seq.deny (i.spec.weak.mp (u.first.weak.mp Seq.top)) n.weak
  have k : Seq Γ (neg (enumerated 5)) := eqMove (l.mp b) n (by decide)
  have w := Seq.gen 120 (Seq.raa last.weak.weak k).intro (fresh (by decide))
  have v := Seq.gen 5 w.intro (fresh (by decide))
  exact (Seq.gen 4 v.intro.intro (fresh (by decide))).intro.proof

def enumerate : Rule Orbit.indices (Induction.result (interval 0)) := by
  have g := Tree.mp (Induction.guardedProof (interval 0)
    ⟨by decide,by decide,by decide,by decide⟩) base
  have s : Seq [Orbit.indices] (Induction.onNaturals (interval 0)) := ⟨step⟩
  exact ((Seq.mp.liftTree g).mp s).intro.proof

def listing := all 120 (imp (mem 120 70) (enumerated 120))

def listRows : Rule (conj Orbit.indices (nat 70)) listing := by
  let d := conj Orbit.indices (nat 70)
  have h : Seq [d] d := Seq.top
  have t : Seq [d] (imp (inductiveAtZero.change 0 70) (interval 70)) :=
    ((Seq.mp.liftTree enumerate).mp h.first).inst 70 (by decide)
  have n : Seq [d] (inductiveAtZero.change 0 70) := Alpha.convert h.second (by decide)
  have m : Seq [mem 120 70,d] (mem 120 70) := Seq.top
  have k := (t.mp n).spec.weak.mp (Seq.intro (Seq.boom m.weak Seq.top))
  exact (Seq.gen 120 k.intro (fresh (by decide))).intro.proof

end LTF.UD1
