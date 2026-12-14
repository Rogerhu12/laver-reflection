import LTF.UD1.PowerUnique
import LTF.UD1.GuardBounds

/-! D14. The two existential values in the actual strict comparison
are arbitrary successful computations of the fixed level and threshold.
Both are compared against the original sized witnesses. -/
namespace LTF.UD1.Powers
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

def smallPower (z : Fin 7) := OpenB.read (B.ArithGraph.exponentiation (5 : Fin 7) 6 z)
def expression (s : Nat) (z : Fin 7) :=
  ex 5 (ex 6 (conj (two 5) (conj (eq s 6) (smallPower z))))

private def readSize (a : Rule (smallPower 3) (power 5 6 3)) :
    Rule (expression 1 3) (pow2 1 3) := by
  let u := conj (two 5) (conj (eq 1 6) (smallPower 3))
  have h : Seq [u] u := Seq.top
  have f : Seq [u] (eq 6 1) := by
    have n : Seq [neg (eq 6 1),u] (neg (eq 6 1)) := Seq.top
    exact Seq.raa (Seq.ax (.refl 6)) (eqMove h.second.first.weak n rfl)
  have p : Seq [u] (power 5 1 3) :=
    exactAt (eqMove f ((Seq.mp.liftTree a).mp h.second.second) (by decide +kernel)) (by decide +kernel)
  have d : Seq [u] (pow2 1 3) := by
    apply Seq.deny (Seq.pair h.first p).weak
    let t := all 158 (neg (conj (two 158) (power 158 1 3)))
    exact exactAt ((Seq.top : Seq [t,u] t).inst 5 (by decide +kernel)) (by decide +kernel)
  exact forgetOne 5 (by decide +kernel) (forgetOne 6 (by decide +kernel) d.intro.proof)

private def readThreshold (a : Rule (smallPower 4) (power 5 6 4)) :
    Rule (expression 0 4) (pow2 0 4) := by
  let u := conj (two 5) (conj (eq 0 6) (smallPower 4))
  have h : Seq [u] u := Seq.top
  have f : Seq [u] (eq 6 0) := by
    have n : Seq [neg (eq 6 0),u] (neg (eq 6 0)) := Seq.top
    exact Seq.raa (Seq.ax (.refl 6)) (eqMove h.second.first.weak n rfl)
  have p : Seq [u] (power 5 0 4) :=
    exactAt (eqMove f ((Seq.mp.liftTree a).mp h.second.second) (by decide +kernel)) (by decide +kernel)
  have d : Seq [u] (pow2 0 4) := by
    apply Seq.deny (Seq.pair h.first p).weak
    let t := all 158 (neg (conj (two 158) (power 158 0 4)))
    exact exactAt ((Seq.top : Seq [t,u] t).inst 5 (by decide +kernel)) (by decide +kernel)
  exact forgetOne 5 (by decide +kernel) (forgetOne 6 (by decide +kernel) d.intro.proof)

/-- Compare any result of the level expression in the translated atom. -/
def sizeFromLaw (a : Rule (smallPower 3) (power 5 6 3)) :
    Rule powLaw (imp (pow2 1 70) (imp (expression 1 3) (eq 3 70))) := by
  let Γ := [expression 1 3,pow2 1 70,powLaw]
  have h : Seq Γ powLaw := Seq.top.weak.weak
  have t : Seq Γ (imp (pow2 1 3) (imp (pow2 1 70) (eq 3 70))) :=
    exactAt (((Seq.mp.liftTree atLevel).mp h).inst 3 (by decide +kernel)) (by decide +kernel)
  have v := (t.mp ((Seq.mp.liftTree (readSize a)).mp (Seq.top : Seq Γ (expression 1 3)))).mp
    (Seq.top.weak : Seq Γ (pow2 1 70))
  exact v.intro.intro.intro.proof

def thresholdFromLaw (a : Rule (smallPower 4) (power 5 6 4)) :
    Rule powLaw (imp (pow2 0 72) (imp (expression 0 4) (eq 4 72))) := by
  let Γ := [expression 0 4,pow2 0 72,powLaw]
  have h : Seq Γ powLaw := Seq.top.weak.weak
  have t : Seq Γ (imp (pow2 0 4) (imp (pow2 0 72) (eq 4 72))) :=
    exactAt (((Seq.mp.liftTree atInput).mp h).inst 4 (by decide +kernel)) (by decide +kernel)
  have v := (t.mp ((Seq.mp.liftTree (readThreshold a)).mp (Seq.top : Seq Γ (expression 0 4)))).mp
    (Seq.top.weak : Seq Γ (pow2 0 72))
  exact v.intro.intro.intro.proof

def valueSize (p : Tree powLaw) (a : Rule (smallPower 3) (power 5 6 3)) :
    Rule (pow2 1 70) (imp (expression 1 3) (eq 3 70)) := Tree.mp (sizeFromLaw a) p

def valueThreshold (p : Tree powLaw) (a : Rule (smallPower 4) (power 5 6 4)) :
    Rule (pow2 0 72) (imp (expression 0 4) (eq 4 72)) := Tree.mp (thresholdFromLaw a) p

private def data := conj (pow2 1 70) (conj (pow2 0 72) (neg (mem 70 72)))
private def proposed := conj (expression 1 3) (conj (expression 0 4) (mem 3 4))

private def reject (p : Tree powLaw) (a : Rule (smallPower 3) (power 5 6 3))
    (b : Rule (smallPower 4) (power 5 6 4)) : Rule data Witness.large := by
  let Γ := [ex 3 (ex 4 proposed),data]
  have h : Seq Γ data := Seq.top.weak
  have d : Seq Γ (mem 70 72) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := proposed::ex 4 proposed::Γ
    have w : Seq Δ proposed := Seq.top
    have x := ((Seq.mp.liftTree (valueSize p a)).mp h.first.weak.weak).mp w.first
    have y := ((Seq.mp.liftTree (valueThreshold p b)).mp h.second.first.weak.weak).mp w.second.first
    have m : Seq Δ (mem 70 4) := eqMove x w.second.second rfl
    exact eqMove y m rfl
  exact (Seq.deny d h.second.second).intro.proof

def fromConversions (p : Tree powLaw) (a : Rule (smallPower 3) (power 5 6 3))
    (b : Rule (smallPower 4) (power 5 6 4)) : Rule sized Witness.large := by
  have h : Seq [sized] sized := Seq.top
  have t := Seq.pair h.second.first.second.second
    (Seq.pair h.second.second.first ((Seq.mp.liftTree GuardBounds.size).mp h))
  exact ((Seq.mp.liftTree (reject p a b)).mp t).intro.proof

end LTF.UD1.Powers
