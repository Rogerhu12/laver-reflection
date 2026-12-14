import LTF.C.GeometryAssembly

namespace LTF.C.Hilbert.C2.Recognition
open Formula
abbrev Rule (p q : Formula) := Tree (imp p q)
def cut {p q r : Formula} (a : Rule p q) (b : Rule q r) : Rule p r := by
  have h : Seq [p] q := (Seq.mp.liftTree a).mp Seq.top
  exact ((Seq.mp.liftTree b).mp h).intro.proof
def both {p q r : Formula} (a : Rule p q) (b : Rule p r) : Rule p (conj q r) := by
  have h : Seq [p] p := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree a).mp h) ((Seq.mp.liftTree b).mp h)).intro.proof
end LTF.C.Hilbert.C2.Recognition

/-! The old formula is frozen for the contamination regression. The positive test uses the repaired height formula. -/
namespace LTF.C.Hilbert.C2.Recognition.Guard
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Height (clean F pool describes D T tests cell lookup memberOfValue inSquare)
open Descent (edge R)

def old (x : Nat) := conj (mem F pool) (describes D x F)
def result := conj (clean T) (tests D (iff (cell T) lookup))
def unguarded := all 3 (all F (all T (imp (old 3) (imp result (edge R 3 T)))))
def accept (p : Formula) :=
  all 3 (all F (all T (imp (conj p (old 3)) (imp result (edge R 3 T)))))
def guarded := accept (clean 3)
def dirty := accept (neg (clean 3))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def rejoin : Rule (conj guarded dirty) unguarded := by
  let Γ := [result, old 3, conj guarded dirty]
  have d : Seq Γ (conj guarded dirty) := Seq.top.weak.weak
  have x : Seq Γ (old 3) := Seq.top.weak
  have y : Seq Γ result := Seq.top
  have s : Seq Γ (edge R 3 T) := by
    let Δ := neg (edge R 3 T) :: Γ
    have n : Seq Δ (neg (edge R 3 T)) := Seq.top
    have bad : Seq Δ (neg (clean 3)) := by
      apply Seq.deny _ n.weak
      exact (d.first.spec.spec.spec.weak.weak.mp (Seq.pair Seq.top x.weak.weak)).mp y.weak.weak
    exact Seq.raa ((d.second.spec.spec.spec.weak.mp (Seq.pair bad x.weak)).mp y.weak) n
  have a := Seq.gen T s.intro.intro (fresh (by decide))
  have b := Seq.gen F a (fresh (by decide))
  exact (Seq.gen 3 b (fresh (by decide))).intro.proof

def combine {p : Formula} (a : Rule p guarded) (b : Rule p dirty) :
    Rule p unguarded := cut (both a b) rejoin

/-- The two conditions are individually necessary even with no
hypothesis about how R or the pool was constructed. -/
def necessary (p : Formula) :
    Rule unguarded (accept p) := by
  let Γ := [result,conj p (old 3),unguarded]
  have h : Seq Γ unguarded := Seq.top.weak.weak
  have t : Seq Γ (conj p (old 3)) := Seq.top.weak
  have u := (h.spec.spec.spec.mp t.second).mp (Seq.top : Seq Γ result)
  have v := Seq.gen T u.intro.intro (fresh (by decide))
  have w := Seq.gen F v (fresh (by decide))
  exact (Seq.gen 3 w (fresh (by decide))).intro.proof

/-- Regression for the proposed edit at the point where the original
simultaneous proof applies the recognition rule. -/
def useGuard : Rule (conj guarded (conj (clean 3) (conj Height.traceData result)))
    (edge R 3 T) := by
  let p := conj guarded (conj (clean 3) (conj Height.traceData result))
  have h : Seq [p] p := Seq.top
  have k := h.second.second
  exact ((h.first.spec.spec.spec.mp k.first.first).mp k.second).intro.proof

/-- Clean representatives of the same F cannot differ by extra members. -/
def unique : Rule (conj (clean 47) (old 47)) (imp (conj (clean 48) (old 48)) (eq 47 48)) := by
  let Γ := [conj (clean 48) (old 48),conj (clean 47) (old 47)]
  have l : Seq Γ (conj (clean 47) (old 47)) := Seq.top.weak
  have r : Seq Γ (conj (clean 48) (old 48)) := Seq.top
  have a : Seq Γ (tests D (iff (cell 47) (cell 48))) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    have u : Seq (inSquare D::Γ) (iff (cell 47) (memberOfValue F)) :=
      l.second.second.spec.spec.weak.mp Seq.top
    have v : Seq (inSquare D::Γ) (iff (cell 48) (memberOfValue F)) :=
      r.second.second.spec.spec.weak.mp Seq.top
    exact Seq.pair (Seq.intro (v.second.weak.mp (u.first.weak.mp Seq.top)))
      (Seq.intro (u.second.weak.mp (v.first.weak.mp Seq.top)))
  exact ((((Seq.mp.liftTree PairExt.compare).mp l.first).mp r.first).mp a).intro.intro.proof

theorem repaired : Height.recognize = guarded := rfl
example : unguarded ≠ Height.recognize := by decide +kernel

def positive : Rule Geometry.ticket guarded := Geometry.recognize

#print axioms positive
#print axioms useGuard
end LTF.C.Hilbert.C2.Recognition.Guard
