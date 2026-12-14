import LTF.UD1.CellWrite
import LTF.UD1.ZeroSteps
import LTF.UD1.RadixWrite

/-! D08. At address n the new code is r + B^n*x. Use quotient zero
and remainder r. Its bound comes from the old prefix, without assuming
that the old code is nonzero. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Radix
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh)
open PackingPrefix (address)


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def terms := conj (mul 136 122 138) (add 2 138 137)
private def factors := conj (mul 134 125 125) (add 122 125 122)
private def dataAt := conj CellWrite.common (conj (CellWrite.guards 2)
  (conj (mul 134 125 125) (conj (add 122 125 122) terms)))

private def put : Rule (conj (vacuous 125) (conj address dataAt)) Append.lastWitness := by
  have e : Seq [] (imp (conj (vacuous 125) (conj address dataAt)) Append.lastWitness) :=
    exactAt (((Seq.mp.liftTree (Tree.generalize 132 (Tree.generalize 133
      CellWrite.last))).inst 125 (by decide +kernel)).inst 122 (by decide +kernel)) (by decide +kernel)
  exact e.proof

def lastInput := conj addLaw (conj (nat 70) (conj (N 2)
  (conj (N 137) (conj old (conj (mem 122 70) equation)))))

private def withNames := conj (vacuous 125) (conj one (conj (succAt 137 126) lastInput))

private def unused : Rule withNames (mem 125 126) := by
  have h : Seq [withNames] withNames := Seq.top
  have n := h.second.second.second.second.second.second.first
  have b : Seq [withNames] (imp (N 137) (OrbitCover.interval 137)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 137 (by decide +kernel)
  have v : Seq [withNames] (imp (vacuous 125) (le 125 137)) :=
    (b.mp n).first.inst 125 (by decide +kernel)
  have t : Seq [withNames] (iff (mem 125 126) (le 125 137)) :=
    h.second.second.first.inst 125 (by decide +kernel)
  exact (t.second.mp (v.mp h.first)).intro.proof

private def boundChecks : Rule withNames (CellWrite.guards 2) := by
  have h : Seq [withNames] withNames := Seq.top
  have t := h.second.second.second.second.second
  have a := t.second.second
  have z : Seq [withNames] (imp (vacuous 125) (N 125)) :=
    (Seq.mp.liftTree Iteration.emptyNat).inst 125 (by decide +kernel)
  have x := (Seq.mp.liftTree allowedDigit).mp
    (Seq.pair a.first.second.first a.second.first)
  have q := (Seq.mp.liftTree unused).mp h
  exact (Seq.pair (z.mp h.first) (Seq.pair t.first
    (Seq.pair x (Seq.pair q a.first.second.second.second)))).intro.proof

private def zeros : Rule withNames factors := by
  have h : Seq [withNames] withNames := Seq.top
  have t := h.second.second.second.second
  have o := t.second.second.second.first
  have n : Seq [withNames] (N 134) := Alpha.convert o.second.second.first.first (by decide +kernel)
  have m : Seq [withNames] (imp (N 70) (down 70)) :=
    (Seq.mp.liftTree membersNatural).inst 70 (by decide +kernel)
  have k : Seq [withNames] (imp (mem 122 70) (N 122)) :=
    (m.mp (Alpha.convert t.first (by decide +kernel))).inst 122 (by decide +kernel)
  have x := k.mp t.second.second.second.second.first
  have p := (Seq.mp.liftTree timesEmpty).mp (Seq.pair n h.first)
  have a := (Seq.mp.liftTree plusEmpty).mp (Seq.pair x h.first)
  exact (Seq.pair p a).intro.proof

private def operands : Rule withNames (imp (eq 128 4) CellWrite.common) := by
  let Γ := [eq 128 4,withNames]
  have h : Seq Γ withNames := Seq.top.weak
  have t := h.second.second.second
  have n := t.second.second.second.first
  have o := t.second.second.second.second.first
  have u := h.second.first
  have a := (((Seq.mp.liftTree AddOne.atSize).mp t.first).mp t.second.first).mp u
  have e : Seq Γ (imp (eq 128 4) (eq 4 128)) :=
    ((Seq.mp.liftTree Iteration.reverseEq).inst 128 (by decide +kernel)).inst 4 (by decide +kernel)
  have p : Seq Γ (pow 134 128 136) :=
    exactAt (eqMove (e.mp Seq.top) ((Seq.mp.liftTree previous).mp o) (by decide +kernel)) (by decide +kernel)
  have b : Seq Γ (imp (nat 137) (imp one (iff (add 137 124 126) (succAt 137 126)))) :=
    exactAt ((((Seq.mp.liftTree AddOne.comparison).mp t.first).inst 137
      (by decide +kernel)).inst 126 (by decide +kernel)) (by decide +kernel)
  have v := ((b.mp (Alpha.convert n (by decide +kernel))).mp u).second.mp h.second.second.first
  have z := a.second.mp o.second.first
  exact (Seq.pair (Seq.pair u z) (Seq.pair p v)).intro.intro.proof

private def atPosition : Rule withNames (imp address (imp (eq 128 4) Append.lastWitness)) := by
  let Γ := [eq 128 4,address,withNames]
  have h : Seq Γ withNames := Seq.top.weak.weak
  have a : Seq Γ address := Seq.top.weak
  have b := ((Seq.mp.liftTree operands).mp h).mp (Seq.top : Seq Γ (eq 128 4))
  have g := (Seq.mp.liftTree boundChecks).mp h
  have f := (Seq.mp.liftTree zeros).mp h
  have e : Seq Γ equation := h.second.second.second.second.second.second.second.second.second
  have w : Seq Γ Append.lastWitness := by
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide +kernel)
    have r : Seq (terms::Γ) dataAt := Seq.pair b.weak (Seq.pair g.weak
      (Seq.pair f.first.weak (Seq.pair f.second.weak Seq.top)))
    exact (Seq.mp.liftTree put).mp (Seq.pair h.first.weak (Seq.pair a.weak r))
  exact w.intro.intro.intro.proof

def last : Rule lastInput (imp address (imp (eq 128 4) Append.lastWitness)) := by
  have h : Seq [lastInput] lastInput := Seq.top
  have z : Seq [lastInput] (ex 125 (vacuous 125)) := Alpha.convert (Seq.ax .empty) (by decide +kernel)
  have u : Seq [lastInput] (ex 124 one) := Seq.mp.liftTree AddOne.oneExists
  have r : Seq [lastInput] (imp (N 137) (ex 5 (succAt 137 5))) :=
    (Seq.mp.liftTree Iteration.supply).inst 137 (by decide +kernel)
  have v : Seq [lastInput] (ex 126 (succAt 137 126)) :=
    Alpha.convert (r.mp h.second.second.second.first) (by decide +kernel)
  have d : Seq [lastInput] (imp address (imp (eq 128 4) Append.lastWitness)) := by
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx u.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx z.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree atPosition).mp
      (Seq.pair Seq.top (Seq.pair Seq.top.weak (Seq.pair Seq.top.weak.weak h.weak.weak.weak)))
  exact d.intro.proof

#print axioms last
end LTF.UD1.Radix
