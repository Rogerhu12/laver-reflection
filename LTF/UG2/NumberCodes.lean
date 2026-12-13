import LTF.U1.Rules
import LTF.C.SyntaxTags

/-! Adapted for G14 from UG3/NumberCodes.lean.
    Internal indices of a natural number and the five syntax tags are
    natural. This uses the induction principle inside the calculus. -/
namespace LTF.UG2.CodeClosure
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open SyntaxTags (label)
set_option maxRecDepth 8192

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def natAt (x : Nat) := Statement.inductiveAtZero.change 0 x
def segment (x : Nat) := all 60 (imp (mem 60 x) (natAt 60))

private def zero : Tree (Induction.base (segment 0)) := by
  have h : Seq [vacuous 4] (vacuous 4) := Seq.top
  have e : Seq [vacuous 4] (neg (mem 60 4)) := h.inst 60 (by decide)
  have u : Seq [vacuous 4] (imp (mem 60 4) (natAt 60)) :=
    Seq.intro (Seq.boom Seq.top e.weak)
  exact .generalize 4 (Seq.gen 60 u (fresh (by decide))).intro.proof

private def advance : Tree (Induction.onNaturals (segment 0)) := by
  let Γ := [mem 60 5,succAt 4 5,segment 4,natAt 4]
  have h : Seq Γ (natAt 4) := Seq.top.weak.weak.weak
  have a : Seq Γ (segment 4) := Seq.top.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have u : Seq Γ (iff (mem 60 5) (imp (neg (mem 60 4)) (eq 60 4))) :=
    s.inst 60 (by decide)
  have n : Seq (neg (natAt 60)::Γ) (neg (mem 60 4)) :=
    Seq.deny (a.spec.weak.weak.mp Seq.top) Seq.top.weak
  have k : Seq (neg (natAt 60)::Γ) (neg (natAt 4)) :=
    eqMove ((u.first.mp Seq.top).weak.mp n) Seq.top (by decide)
  have d := Seq.gen 60 (Seq.raa h.weak k).intro (fresh (by decide))
  have b := Seq.gen 5 d.intro (fresh (by decide))
  exact .generalize 4 b.intro.intro.proof

def initial : Rule (natAt 6) (segment 6) := by
  have h := Induction.guardedProof (segment 0) ⟨by decide,by decide,by decide,by decide⟩
  have a : Seq [] (Induction.result (segment 0)) := ⟨.mp (.mp h zero) advance⟩
  exact (a.inst 6 (by decide)).proof

private def initialLabel : Rule (label 0) (natAt 15) := by
  have u : Seq [] (imp (vacuous 15) (natAt 15)) :=
    (Seq.mp.liftTree Induction.natBase).inst 15 (by decide)
  exact u.proof

private def tagged (k : Nat) :=
  neg (all 60 (imp ((label k).change 15 60) (neg (succAt 60 15))))

private def increment (k : Nat) (d : Rule (label k) (natAt 15))
    (ok : (label k).allowed 15 60 = true)
    (al : Alpha.check 64 (label (k+1)) (tagged k) = true) :
    Rule (label (k+1)) (natAt 15) := by
  let Γ := [succAt 60 15,(label k).change 15 60,neg (natAt 15)]
  have t : Seq Γ (imp ((label k).change 15 60) (natAt 60)) :=
    (Seq.mp.liftTree (.generalize 15 d)).inst 60
      (Bool.and_eq_true_iff.mpr ⟨ok,by decide⟩)
  have a : Seq Γ (imp (natAt 60) (all 5 (imp (succAt 60 5) (natAt 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 60 (by decide)
  have v : Seq Γ (imp (succAt 60 15) (natAt 15)) :=
    (a.mp (t.mp Seq.top.weak)).inst 15 (by decide)
  have y : Seq [neg (natAt 15)] (all 60 (imp ((label k).change 15 60)
      (neg (succAt 60 15)))) :=
    Seq.gen 60 (Seq.deny (v.mp Seq.top) Seq.top.weak.weak).intro (fresh (by decide))
  have e : Seq [label (k+1)] (tagged k) := (Seq.mp.liftTree (Alpha.sound 64 _ _ al)).mp Seq.top
  exact (Seq.raa ((Seq.mp.liftTree y.intro.proof).mp Seq.top) e.weak).intro.proof

def n0 := initialLabel
def n1 := increment 0 n0 (by decide) (by decide)
def n2 := increment 1 n1 (by decide) (by decide)
def n3 := increment 2 n2 (by decide) (by decide)
def n4 := increment 3 n3 (by decide) (by decide)

end LTF.UG2.CodeClosure
