import LTF.UD1.PowerStep

/-! Read a length-zero history with the prescribed output. In the
last query both the quotient and its product with the radix use the
very same empty set. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Radix
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N)


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def beginAt (k : Iteration.Kind) := conj (N 140) (conj (vacuous 4)
  (conj (N 142) (Iteration.initial k 142)))

private def beginGraph (k : Iteration.Kind) : Rule (beginAt k) (Iteration.graph k 4 142) := by
  have h : Seq [beginAt k] (beginAt k) := Seq.top
  have v := (Seq.mp.liftTree (Iteration.startHistory k)).mp h.second
  have n := (Seq.mp.liftTree Iteration.emptyNat).spec.mp h.second.first
  exact (Seq.pair h.first (Seq.pair n v)).intro.proof

private def baseAdd : Rule (beginAt .add) (add 140 4 142) :=
  cut (beginGraph .add) (Alpha.sound 200 _ _ (by decide +kernel))

private def baseMul : Rule (beginAt .mul) (mul 140 4 142) :=
  cut (beginGraph .mul) (Alpha.sound 200 _ _ (by decide +kernel))

def plusEmpty : Rule (conj (N 122) (vacuous 125)) (add 122 125 122) := by
  let H := conj (N 122) (vacuous 125)
  have h : Seq [H] H := Seq.top
  have t : Seq [H] (imp (conj (N 122) (conj (vacuous 125)
      (conj (N 122) (eq 122 122)))) (add 122 125 122)) :=
    exactAt ((((Seq.mp.liftTree (Tree.generalize 140 (Tree.generalize 4
      (Tree.generalize 142 baseAdd)))).inst 122 (by decide +kernel)).inst
      125 (by decide +kernel)).inst 122 (by decide +kernel)) (by decide +kernel)
  exact (t.mp (Seq.pair h.first (Seq.pair h.second
    (Seq.pair h.first (Seq.ax (.refl 122)))))).intro.proof

def timesEmpty : Rule (conj (N 134) (vacuous 125)) (mul 134 125 125) := by
  let H := conj (N 134) (vacuous 125)
  have h : Seq [H] H := Seq.top
  have t : Seq [H] (imp (conj (N 134) (conj (vacuous 125)
      (conj (N 125) (vacuous 125)))) (mul 134 125 125)) :=
    exactAt ((((Seq.mp.liftTree (Tree.generalize 140 (Tree.generalize 4
      (Tree.generalize 142 baseMul)))).inst 134 (by decide +kernel)).inst
      125 (by decide +kernel)).inst 125 (by decide +kernel)) (by decide +kernel)
  have n : Seq [H] (imp (vacuous 125) (N 125)) :=
    (Seq.mp.liftTree Iteration.emptyNat).inst 125 (by decide +kernel)
  exact (t.mp (Seq.pair h.first (Seq.pair h.second
    (Seq.pair (n.mp h.second) h.second)))).intro.proof

#print axioms plusEmpty
#print axioms timesEmpty
end LTF.UD1.Radix
