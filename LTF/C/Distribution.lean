import LTF.C.Stage
import LTF.C.Lift
import LTF.C.PairExt

/-! A separate interpolant can be chosen at each visible pair.
The graph equation follows from pair preservation and membership.
The two local agreements need only hold on the indicated segment.
The final step identifies the two clean graphs by extensionality. -/
namespace LTF.C.Hilbert.Distribution
open Formula
open Descent (edge)
open Stage (mul elt total triangle ld)
open Height (cell tests)

def window := 68
def agree (c d : Nat) := tests window (iff (cell c) (cell d))
def coherent (f : Nat) := all 73 (all 74 (all 75 (all 76
  (imp (conj (edge f 73 74) (edge f 75 76))
    (imp (agree 73 75) (iff (cell 74) (cell 76)))))))

/-- A local test on one side of the square. The two domain objects
agree on the segment but need not be the same set. -/
def side (out f c d s : Nat) := conj (edge f c d)
  (conj (iff (cell out) (cell d)) (conj (agree c s) (coherent f)))
def left := side 47 60 69 70 64
def right := side 48 62 71 72 65
def data := conj Lift.given (conj left right)
def names := [60,61,62,63,64,65,66,67,68,69,70,71,72]
def query := iff (cell 47) (cell 48)
def localTest := tests Height.D (Height.block names data)
def equalityData := conj (Height.clean 47) (conj (Height.clean 48) localTest)

def args := conj (elt 41) (conj (elt 42) (elt 43))
def forProducts (p : Formula) :=
  all 41 (all 42 (all 43 (imp args (all 44 (all 45 (all 46 (imp triangle
    (all 47 (imp (mul 41 46 47) p)))))))))
def readings := forProducts (all 48 (imp (mul 44 45 48) equalityData))

variable {Γ : List Formula} {p q r : Formula}

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def chain (a : Seq Γ (iff p q)) (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

private def localQuery : Seq [data] query := by
  have d : Seq [data] data := Seq.top
  have e := (Seq.mp.liftTree Lift.commute).mp d.first
  have a := d.second.first
  have b := d.second.second
  have m := d.first.first.second.second
  have ca : Seq [data] (imp (conj (edge 60 69 70) (edge 60 64 66))
      (imp (agree 69 64) (iff (cell 70) (cell 66)))) :=
    (((a.second.second.second.inst 69 (by decide)).inst 70 (by decide)).inst 64
      (by decide)).inst 66 (by decide)
  have cb : Seq [data] (imp (conj (edge 62 71 72) (edge 62 65 67))
      (imp (agree 71 65) (iff (cell 72) (cell 67)))) :=
    (((b.second.second.second.inst 71 (by decide)).inst 72 (by decide)).inst 65
      (by decide)).inst 67 (by decide)
  have lhs := chain a.second.first ((ca.mp (Seq.pair a.first m.first)).mp a.second.second.first)
  have rhs := chain b.second.first
    ((cb.mp (Seq.pair b.first m.second.second)).mp b.second.second.first)
  have z : Seq [data] (iff (cell 47) (cell 67)) := eqMove e lhs (by decide)
  exact chain z (Seq.pair rhs.second rhs.first)

private def extensional : Tree (imp equalityData (eq 47 48)) := by
  have h : Seq [equalityData] equalityData := Seq.top
  have d : Seq [equalityData] (tests Height.D query) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    have a := h.second.second.spec.spec.weak.mp
      (Seq.top : Seq [Height.inSquare Height.D,equalityData] (Height.inSquare Height.D))
    have b : Seq [Height.block names data] query := Height.unpack names localQuery (by decide)
    exact (Seq.mp.liftTree b.intro.proof).mp a
  exact ((((Seq.mp.liftTree PairExt.compare).mp h.first).mp h.second.first).mp d).intro.proof

def pair := conj (elt 41) (elt 42)
def inhabited := all 41 (all 42 (imp pair (ex 48 (mul 41 42 48))))
def typed := all 41 (all 42 (imp pair (all 49 (imp (mul 41 42 49) (elt 49)))))
private def product := conj (elt 43) (conj (mul 41 42 43)
  (all 44 (imp (mul 41 42 44) (eq 43 44))))

private def outputs : Tree (imp total (conj inhabited typed)) := by
  have h : Seq [total] total := Seq.top
  have d : Seq [pair,total] (ex 43 product) := h.spec.spec.weak.mp Seq.top
  have a : Seq [total] inhabited := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.gen 42 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
    have p : Seq [product,pair,total] product := Seq.top
    apply Seq.deny p.second.first.weak
    have r : Seq [all 48 (neg (mul 41 42 48)),product,pair,total]
        (all 48 (neg (mul 41 42 48))) := Seq.top
    exact r.inst 43 (by decide)
  have b : Seq [total] typed := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.gen 42 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
    have p : Seq [product,pair,total] product := Seq.top
    apply Seq.gen 49 _ (fresh (by decide))
    apply Seq.intro
    have j : Seq [product,pair,total] (imp (mul 41 42 49) (eq 43 49)) :=
      p.second.second.inst 49 (by decide)
    exact eqMove (j.weak.mp Seq.top) p.first.weak (by decide)
  exact (Seq.pair a b).intro.proof

private def ctx := [mul 41 46 47,triangle,args,readings,total]
private def other : Seq ctx (ex 48 (mul 44 45 48)) := by
  have a : Seq ctx args := Seq.top.weak.weak
  have b : Seq ctx triangle := Seq.top.weak
  have t : Seq ctx total := Seq.top.weak.weak.weak.weak
  have f := (Seq.mp.liftTree outputs).mp t
  have c : Seq ctx (imp (mul 41 42 44) (elt 44)) :=
    (f.second.spec.spec.mp (Seq.pair a.first a.second.first)).inst 44 (by decide)
  have d : Seq ctx (imp (conj (elt 41) (elt 43))
      (all 49 (imp (mul 41 43 49) (elt 49)))) := f.second.spec.inst 43 (by decide)
  have k : Seq ctx (imp (mul 41 43 45) (elt 45)) :=
    (d.mp (Seq.pair a.first a.second.second)).inst 45 (by decide)
  have l : Seq ctx (imp (conj (elt 44) (elt 45)) (ex 48 (mul 44 45 48))) :=
    (f.first.inst 44 (by decide)).inst 45 (by decide)
  exact l.mp (Seq.pair (c.mp b.first) (k.mp b.second.first))

private def finish : Seq ctx (mul 44 45 47) := by
  have r : Seq ctx readings := Seq.top.weak.weak.weak
  have h := (((r.spec.spec.spec.mp (Seq.top.weak.weak : Seq ctx args)).spec.spec.spec.mp
    Seq.top.weak).spec.mp Seq.top).spec
  apply Seq.obtainEx other _ (fresh (by decide)) (by decide)
  have u : Seq (mul 44 45 48::ctx) (mul 44 45 48) := Seq.top
  have e := (Seq.mp.liftTree extensional).mp (h.weak.mp u)
  have c : Seq (mul 44 45 48::ctx) (mul 44 45 47) := by
    apply Seq.raa u.weak
    exact eqMove e.weak Seq.top (by decide)
  exact c

def derive : Tree (imp total (imp readings ld)) := by
  have d : Seq [readings,total] ld := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.gen 42 _ (fresh (by decide))
    apply Seq.gen 43 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 44 _ (fresh (by decide))
    apply Seq.gen 45 _ (fresh (by decide))
    apply Seq.gen 46 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 47 _ (fresh (by decide))
    exact finish.intro
  exact d.intro.intro.proof

end LTF.C.Hilbert.Distribution
