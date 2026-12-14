import LTF.UD1.StepValue
import LTF.UD1.Forward
import LTF.UD1.GuardBounds

namespace LTF.UD1.StepValue
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)
open View
private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def first (z : Nat) := (lit 1 144).change 144 z
def last (z : Nat) := (lit 0 144).change 144 z
def target (z : Nat) := (term 144).change 144 z

def firstSub : Sub given (eq 124) first := by
  have h : Seq [eq 124 144,given] given := Seq.top.weak
  have e : Seq [eq 124 144,given] (eq 124 144) := Seq.top
  have r : Seq [eq 124 144,given] (lit 1 144) := recast (eqMove e h.second.first (by decide +kernel)) (by decide +kernel)
  exact substitute (p:=eq 124) (q:=first)
    (by unfold first; rw [change_same]; exact r.intro.intro.proof)
    (by decide +kernel) (by unfold first; rw [change_same]; decide +kernel)
    (fun _ => rfl) (by intro j; unfold first; rw [change_same])

def lastSub : Sub given (eq 125) last := by
  have h : Seq [eq 125 144,given] given := Seq.top.weak
  have e : Seq [eq 125 144,given] (eq 125 144) := Seq.top
  have r : Seq [eq 125 144,given] (lit 0 144) := recast (eqMove e h.second.second.first (by decide +kernel)) (by decide +kernel)
  exact substitute (p:=eq 125) (q:=last)
    (by unfold last; rw [change_same]; exact r.intro.intro.proof)
    (by decide +kernel) (by unfold last; rw [change_same]; decide +kernel)
    (fun _ => rfl) (by intro j; unfold last; rw [change_same])

def targetSub : Sub given (eq 126) target := by
  have h : Seq [eq 126 144,given] given := Seq.top.weak
  have e : Seq [eq 126 144,given] (eq 126 144) := Seq.top
  have r : Seq [eq 126 144,given] (term 144) := recast (eqMove e ((Seq.mp.liftTree chosen).mp h) (by decide +kernel)) (by decide +kernel)
  exact substitute (p:=eq 126) (q:=target)
    (by unfold target; rw [change_same]; exact r.intro.intro.proof)
    (by decide +kernel) (by unfold target; rw [change_same]; decide +kernel)
    (fun _ => rfl) (by intro j; unfold target; rw [change_same])

def output := conj (imp (mem 126 70) (entry 120 124 126))
  (imp (eq 126 70) (entry 120 124 125))
def branches := conj (imp (guardAt mem) (cell sizeTerm (eq 120) first target))
  (imp (guardAt eq) (cell sizeTerm (eq 120) first last))

def convert : Map given output branches := by
  have d : Sub given (eq 70) sizeTerm := fun i l u => strengthen project (sizeSub i l u)
  have f : Clear given := clear (by decide +kernel)
  exact pair (arr normal (applyCell f d (reflSub _) firstSub targetSub))
    (arr wrap (applyCell f d (reflSub _) firstSub lastSub))

def facts := conj (mem 120 70) (conj packed given)

def record : Rule facts output := by
  have h : Seq [facts] facts := Seq.top
  have t : Seq [facts] given := h.second.second
  have p : Seq [facts] packed := h.second.first
  have s : Seq [facts] sized := p.first.first.first
  have m := ((Seq.mp.liftTree GuardBounds.firstRow).mp s).mp t.second.first
  have z := ((Seq.mp.liftTree GuardBounds.outputZero).mp s).mp t.second.second.first
  have g := p.first.first.second.second.first
  have j := ((((g.spec.mp h.first).spec.mp t.second.first).spec.mp
    t.second.second.first).spec.mp t.second.second.second.first)
  have a := (Seq.mp.liftTree Forward.at120_124_126).mp p.second.second.second
  have b := (Seq.mp.liftTree Forward.at120_124_125).mp p.second.second.second
  have rc := Seq.pair h.first m
  have d : Seq [mem 126 70,facts] (entry 120 124 126) :=
    (a.weak.mp (Seq.pair rc.weak Seq.top)).mp (j.first.weak.mp Seq.top)
  have e : Seq [eq 126 70,facts] (entry 120 124 125) :=
    (b.mp (Seq.pair rc z)).weak.mp (j.second.weak.mp Seq.top)
  exact (Seq.pair d.intro e.intro).intro.proof

def asTerms : Rule facts branches := by
  have h : Seq [facts] facts := Seq.top
  exact (((Seq.mp.liftTree convert).mp h.second.second).mp
    ((Seq.mp.liftTree record).mp h)).intro.proof

#print axioms convert
#print axioms record
end LTF.UD1.StepValue
