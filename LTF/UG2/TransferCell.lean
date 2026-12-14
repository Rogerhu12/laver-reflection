import LTF.UG2.Relation

/-! Local comparison for geometric interchange.

Use two levels A = V_a and E = V_d. E contains the A-pieces and all
pairs from A. A set T containing the E-piece of the middle trace can be
tested at a set B and a pair. A test does not require the value of any
embedding at B to belong to the domain. -/
namespace LTF.UG2.TransferCell
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open Descent (edge)
open Relation (fresh)

set_option maxRecDepth 8192

variable {Γ : List Formula} {p q r : Formula}

def chain (h : Seq Γ (iff p q)) (t : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (t.first.weak.mp (h.first.weak.mp Seq.top)))
    (Seq.intro (h.second.weak.mp (t.second.weak.mp Seq.top)))

def flip (h : Seq Γ (iff p q)) : Seq Γ (iff q p) := Seq.pair h.second h.first

def same (v b c : Nat) := tests v (iff (cell b) (cell c))
def probe (t b : Nat) :=
  ex 79 (conj (Lift.ordered 79 15 16) (edge t b 79))

/-- The graph test on each pair from A can be computed in T at B. -/
def reads (a l t b : Nat) := tests a (iff (cell l) (probe t b))

/-- One uniform assertion over all sets that grow. All parameters in a
transfer can be chosen below the bound on the domain. -/
def atLevel (v e t : Nat) := all 82 (all 83 (imp (conj (mem 82 e) (mem 83 e))
    (imp (same v 82 83) (tests v (iff (probe t 82) (probe t 83))))))
def fits (v e : Nat) := tests v (all 79 (imp (Lift.ordered 79 15 16) (mem 79 e)))
def expands (v t : Nat) := all 87 (imp (mem 87 v) (edge t v 87))
def inside (v e : Nat) := all 84 (imp (mem 84 v) (mem 84 e))
def admissible (v e t : Nat) := conj (mem v e) (conj (inside v e)
  (conj (fits v e) (expands v t)))
def preserves (e t : Nat) := all 81 (imp (admissible 81 e t) (atLevel 81 e t))

/-- Slots 60,61 are A,E. Slots 62,63,64,65 are respectively the A-piece
of z, the A-piece of xz, the A-piece of yz, and the E-piece of y.
The images of B,L,T are 66,67,68. The images of A,E are 69,70. -/
def origin := conj (reads 60 64 65 62) (preserves 61 65)
def image := conj (reads 69 67 68 66) (preserves 70 68)

def view := conj (mem 63 61)
  (conj (all 79 (imp (Lift.ordered 79 15 16) (mem 79 61))) (same 61 44 68))

/-- Both arguments lie in E, so the test of xy can use f(T) even if
f(T) has entries outside the original domain. -/
def replaceGraph : Rule view (iff (probe 44 63) (probe 68 63)) := by
  have h : Seq [view] view := Seq.top
  have v : Seq [view] (imp (conj (mem 63 61) (mem 79 61))
      (iff (edge 44 63 79) (edge 68 63 79))) :=
    (h.second.second.inst 63 (by decide +kernel)).inst 79 (by decide +kernel)
  have q : Seq [Lift.ordered 79 15 16,view] (iff (edge 44 63 79) (edge 68 63 79)) :=
    v.weak.mp (Seq.pair h.first.weak (h.second.first.spec.weak.mp Seq.top))
  have d : Seq [view] (iff (probe 44 63) (probe 68 63)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
      let Γ := [conj (Lift.ordered 79 15 16) (edge 44 63 79),probe 44 63,view]
      have t : Seq Γ (conj (Lift.ordered 79 15 16) (edge 44 63 79)) := Seq.top
      exact Seq.witness 79 (Seq.pair t.first
        ((q.intro.weak.weak.mp t.first).first.mp t.second))
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
      let Γ := [conj (Lift.ordered 79 15 16) (edge 68 63 79),probe 68 63,view]
      have t : Seq Γ (conj (Lift.ordered 79 15 16) (edge 68 63 79)) := Seq.top
      exact Seq.witness 79 (Seq.pair t.first
        ((q.intro.weak.weak.mp t.first).second.mp t.second))
  exact d.intro.proof

def pieces := conj (piece 45 60 63)
  (conj (all 81 (imp (mem 81 60) (mem 81 D))) (same 60 45 66))

/-- On the actual level A the restriction of xz agrees with f(B).
Neither the whole of f(B) nor its rank is identified with that restriction. -/
def replaceInput : Rule pieces (same 60 66 63) := by
  have h : Seq [pieces] pieces := Seq.top
  have d : Seq [pieces] (same 60 66 63) := by
    apply Seq.gen 15 _ (fresh (by decide +kernel))
    apply Seq.gen 16 _ (fresh (by decide +kernel))
    apply Seq.intro
    have t : Seq [inSquare 60,pieces] (inSquare 60) := Seq.top
    have u : Seq [pieces] (imp (mem 15 60) (mem 15 D)) :=
      h.second.first.inst 15 (by decide +kernel)
    have v : Seq [pieces] (imp (mem 16 60) (mem 16 D)) :=
      h.second.first.inst 16 (by decide +kernel)
    have a := h.first.second.spec.spec.weak.mp
      (Seq.pair (u.weak.mp t.first) (v.weak.mp t.second))
    have b := h.second.second.spec.spec.weak.mp t
    have c : Seq [inSquare 60,pieces] (iff (cell 45) (cell 63)) :=
      Seq.pair (Seq.intro (a.second.weak.mp (Seq.pair t.weak Seq.top)))
        (Seq.intro (a.first.weak.mp Seq.top).second)
    exact chain (flip b) c
  exact d.intro.proof

/-- The images of the two parameters belong to f(E). Crucially the
transferred test is available at the *original* A. -/
def scope := conj (admissible 60 70 68) (conj (mem 66 70) (mem 63 70))

private def useImage : Rule (conj image (conj scope (same 60 66 63)))
    (tests 60 (iff (probe 68 66) (probe 68 63))) := by
  let s := conj image (conj scope (same 60 66 63))
  have h : Seq [s] s := Seq.top
  have f : Seq [s] (imp (admissible 60 70 68) (all 82 (all 83
      (imp (conj (mem 82 70) (mem 83 70)) (imp (same 60 82 83)
        (tests 60 (iff (probe 68 82) (probe 68 83)))))))) :=
    h.first.second.inst 60 (by decide +kernel)
  have g : Seq [s] (imp (conj (mem 66 70) (mem 63 70)) (imp (same 60 66 63)
      (tests 60 (iff (probe 68 66) (probe 68 63))))) :=
    ((f.mp h.second.first.first).inst 66 (by decide +kernel)).inst 63 (by decide +kernel)
  exact ((g.mp h.second.first.second).mp h.second.second).intro.proof

def conditions := conj (inSquare 60) (conj (inSquare 69)
  (conj view (conj pieces (conj scope image))))

/-- Evaluate the transferred test, replace its argument on A, and use
agreement of the traces on E. -/
def compare : Rule conditions (iff (cell 67) (probe 44 63)) := by
  have h : Seq [conditions] conditions := Seq.top
  have k := h.second.second
  have u := k.second.second
  have a := u.second.first.spec.spec.mp h.second.first
  have b := (Seq.mp.liftTree replaceInput).mp k.second.first
  have c := (Seq.mp.liftTree useImage).mp
    (Seq.pair u.second (Seq.pair u.first b))
  have e := (Seq.mp.liftTree replaceGraph).mp k.first
  exact (chain (chain a (c.spec.spec.mp h.first)) (flip e)).intro.proof

end LTF.UG2.TransferCell
