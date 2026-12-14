import LTF.UG2.Small

/-! Laws used by the local commuting square in G18. -/
namespace LTF.UG2.SquareLaws
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open Descent (edge)
open Lift (ordered)
open Relation (fresh)

set_option maxRecDepth 8192

def maps := all 110 (all 112 (iff (edge 92 110 112) (conj (mem 110 D) (eq 110 112))))
def closedPairs := tests D (all 123 (imp (ordered 123 15 16) (mem 123 D)))
def localEq (f : Nat) := (Distribution.coherent f).change 68 D
def sameCells (a b : Nat) := tests D (iff (cell a) (cell b))

private def back {Γ : List Formula} {i j : Nat} {p : Formula}
    (e : Seq Γ (eq i j)) (d : Seq Γ (p.change i j)) (ok : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp d

private def pairArgs := conj (edge 92 63 65) (edge 92 64 66)
private def pairData := conj maps closedPairs

def preserve : Rule pairData (Lift.pairs.change 60 92) := by
  let Γ := [ordered 3 63 64,pairArgs,pairData]
  have h : Seq Γ pairData := Seq.top.weak.weak
  have a : Seq Γ pairArgs := Seq.top.weak
  have p : Seq Γ (ordered 3 63 64) := Seq.top
  have x : Seq Γ (iff (edge 92 63 65) (conj (mem 63 D) (eq 63 65))) :=
    (h.first.inst 63 (by decide +kernel)).inst 65 (by decide +kernel)
  have y : Seq Γ (iff (edge 92 64 66) (conj (mem 64 D) (eq 64 66))) :=
    (h.first.inst 64 (by decide +kernel)).inst 66 (by decide +kernel)
  have z : Seq Γ (iff (edge 92 3 3) (conj (mem 3 D) (eq 3 3))) :=
    (h.first.inst 3 (by decide +kernel)).inst 3 (by decide +kernel)
  have f : Seq Γ (imp (conj (mem 63 D) (mem 64 D))
      (all 123 (imp (ordered 123 63 64) (mem 123 D)))) :=
    (h.second.inst 63 (by decide +kernel)).inst 64 (by decide +kernel)
  have i := x.first.mp a.first
  have j := y.first.mp a.second
  have l : Seq Γ (imp (ordered 3 63 64) (mem 3 D)) :=
    (f.mp (Seq.pair i.first j.first)).inst 3 (by decide +kernel)
  have t := z.second.mp (Seq.pair (l.mp p) (Seq.ax (.refl 3)))
  have b : Seq Γ (ordered 3 65 64) := eqMove i.second p (by decide +kernel)
  have c : Seq Γ (ordered 3 65 66) := eqMove j.second b (by decide +kernel)
  have r : Seq Γ (ex 4 (conj (edge 92 3 4) (ordered 4 65 66))) := by
    let n := all 4 (neg (conj (edge 92 3 4) (ordered 4 65 66)))
    have d : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair t c).weak (d.inst 3 (by decide +kernel))
  have v := Seq.gen 3 r.intro (fresh (by decide +kernel))
  have w := Seq.gen 65 (Seq.gen 66 v.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 63 (Seq.gen 64 w (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def member : Rule maps (Lift.members.change 60 92) := by
  let a := conj (edge 92 61 62) (edge 92 3 4)
  let Γ := [mem 3 61,a,maps]
  have h : Seq Γ maps := Seq.top.weak.weak
  have k : Seq Γ a := Seq.top.weak
  have x : Seq Γ (iff (edge 92 61 62) (conj (mem 61 D) (eq 61 62))) :=
    (h.inst 61 (by decide +kernel)).inst 62 (by decide +kernel)
  have y : Seq Γ (iff (edge 92 3 4) (conj (mem 3 D) (eq 3 4))) :=
    (h.inst 3 (by decide +kernel)).inst 4 (by decide +kernel)
  have p : Seq Γ (mem 3 62) := eqMove (x.first.mp k.first).second
    (Seq.top : Seq Γ (mem 3 61)) rfl
  have d : Seq Γ (mem 4 62) := eqMove (y.first.mp k.second).second p rfl
  have v := Seq.gen 3 (Seq.gen 4 d.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 61 (Seq.gen 62 v (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def coherentId : Rule (conj (inSquare D) maps) (localEq 92) := by
  let a := conj (edge 92 73 74) (edge 92 75 76)
  let Γ := [sameCells 73 75,a,conj (inSquare D) maps]
  have h : Seq Γ (conj (inSquare D) maps) := Seq.top.weak.weak
  have k : Seq Γ a := Seq.top.weak
  have t : Seq Γ (sameCells 73 75) := Seq.top
  have x : Seq Γ (iff (edge 92 73 74) (conj (mem 73 D) (eq 73 74))) :=
    (h.second.inst 73 (by decide +kernel)).inst 74 (by decide +kernel)
  have y : Seq Γ (iff (edge 92 75 76) (conj (mem 75 D) (eq 75 76))) :=
    (h.second.inst 75 (by decide +kernel)).inst 76 (by decide +kernel)
  have p : Seq Γ (iff (cell 74) (cell 75)) :=
    eqMove (x.first.mp k.first).second (t.spec.spec.mp h.first) (by decide +kernel)
  have d : Seq Γ (iff (cell 74) (cell 76)) :=
    eqMove (y.first.mp k.second).second p (by decide +kernel)
  have v := Seq.gen 75 (Seq.gen 76 d.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 73 (Seq.gen 74 v (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def coherentLoop : Rule Small.constantRange (localEq 77) := by
  let a := conj (edge 77 73 74) (edge 77 75 76)
  let Γ := [a,Small.constantRange]
  have h : Seq Γ Small.constantRange := Seq.top.weak
  have k : Seq Γ a := Seq.top
  have y : Seq Γ (imp (edge 77 75 76) (eq 76 78)) :=
    (h.inst 75 (by decide +kernel)).inst 76 (by decide +kernel)
  have e : Seq Γ (eq 74 76) := back (p := eq 74 76)
    (y.mp k.second) (h.spec.spec.mp k.first) rfl
  have f : Seq (cell 74::Γ) (cell 76) :=
    eqMove e.weak (Seq.top : Seq (cell 74::Γ) (cell 74)) (by decide +kernel)
  have b : Seq (cell 76::Γ) (cell 74) := back (p := cell 74) e.weak Seq.top (by decide +kernel)
  have d : Seq Γ (imp (sameCells 73 75) (iff (cell 74) (cell 76))) :=
    (Seq.pair f.intro b.intro).weak.intro
  have v := Seq.gen 75 (Seq.gen 76 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 73 (Seq.gen 74 v (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def functional : Rule Small.constantRange (Lift.functional.change 62 77) := by
  let a := conj (edge 77 65 66) (edge 77 65 67)
  let Γ := [a,Small.constantRange]
  have h : Seq Γ Small.constantRange := Seq.top.weak
  have k : Seq Γ a := Seq.top
  have x : Seq Γ (imp (edge 77 65 66) (eq 66 78)) :=
    (h.inst 65 (by decide +kernel)).inst 66 (by decide +kernel)
  have y : Seq Γ (imp (edge 77 65 67) (eq 67 78)) :=
    (h.inst 65 (by decide +kernel)).inst 67 (by decide +kernel)
  have e : Seq Γ (eq 66 67) := back (p := eq 66 67) (y.mp k.second) (x.mp k.first) rfl
  have v := Seq.gen 66 (Seq.gen 67 e.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 65 v (fresh (by decide +kernel))).intro.proof

end LTF.UG2.SquareLaws
