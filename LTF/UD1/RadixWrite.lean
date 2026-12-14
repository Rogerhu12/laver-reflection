import LTF.UD1.RadixBound
import LTF.UD1.Address

/-! D08. Choose a single new code and expose its equation alongside
the next strict bound. The caller keeps the old power, old code and
chosen digit in scope throughout the two digit checks. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Radix
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh give)


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def weightIn := conj mulLaw (conj (nat 136) (N 122))
private def limitIn := conj mulLaw (conj (nat 136) (nat 134))
private def valueIn := conj addLaw (conj (N 2) (nat 138))

private def makeWeight : Rule weightIn (ex 138 weight) := by
  have h : Seq [weightIn] weightIn := Seq.top
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.multiplication)).mp h.first
  let w := conj (nat 142) (mul 136 122 142)
  have t : Seq [weightIn] (imp (conj (nat 136) (nat 122)) (ex 142 w)) :=
    exactAt ((g.inst 136 (by decide +kernel)).inst 122 (by decide +kernel)) (by decide +kernel)
  have n : Seq [weightIn] (nat 122) := Alpha.convert h.second.second (by decide +kernel)
  have d : Seq [weightIn] (ex 138 weight) := by
    apply Seq.obtainEx (t.mp (Seq.pair h.second.first n)) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 142 (Seq.top : Seq [w,weightIn] w) (by decide +kernel) (by decide +kernel)
  exact d.intro.proof

private def makeLimit : Rule limitIn (ex 133 limit) := by
  have h : Seq [limitIn] limitIn := Seq.top
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.multiplication)).mp h.first
  let w := conj (nat 142) (mul 136 134 142)
  have t : Seq [limitIn] (imp (conj (nat 136) (nat 134)) (ex 142 w)) :=
    exactAt ((g.inst 136 (by decide +kernel)).inst 134 (by decide +kernel)) (by decide +kernel)
  have d : Seq [limitIn] (ex 133 limit) := by
    apply Seq.obtainEx (t.mp h.second) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 142 (Seq.top : Seq [w,limitIn] w) (by decide +kernel) (by decide +kernel)
  exact d.intro.proof

private def makeValue : Rule valueIn (ex 137 value) := by
  have h : Seq [valueIn] valueIn := Seq.top
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.addition)).mp h.first
  let w := conj (nat 142) (add 2 138 142)
  have t : Seq [valueIn] (imp (conj (nat 2) (nat 138)) (ex 142 w)) :=
    exactAt ((g.inst 2 (by decide +kernel)).inst 138 (by decide +kernel)) (by decide +kernel)
  have n : Seq [valueIn] (nat 2) := Alpha.convert h.second.first (by decide +kernel)
  have d : Seq [valueIn] (ex 137 value) := by
    apply Seq.obtainEx (t.mp (Seq.pair n h.second.second)) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 142 (Seq.top : Seq [w,valueIn] w) (by decide +kernel) (by decide +kernel)
  exact d.intro.proof

def digitInput := conj addLaw (conj mulLaw (conj (succAt 4 5) (conj (N 2)
  (conj old (conj (N 122) (mem 122 134))))))

def equation := ex 138 (conj (mul 136 122 138) (add 2 138 137))
def chosen := conj ((PackingPrefix.sizedAt 5).change 2 137) equation

def write : Rule digitInput (ex 137 chosen) := by
  have h : Seq [digitInput] digitInput := Seq.top
  have m := h.second.first
  have p := h.second.second.second
  have o := p.second.first
  have x := p.second.second
  have n := (Seq.mp.liftTree scaleNatural).mp o
  have b : Seq [digitInput] (nat 134) := o.second.second.first.first
  have r := (Seq.mp.liftTree makeWeight).mp (Seq.pair m (Seq.pair n x.first))
  have t := (Seq.mp.liftTree makeLimit).mp (Seq.pair m (Seq.pair n b))
  have d : Seq [digitInput] (ex 137 chosen) := by
    apply Seq.obtainEx r _ (fresh (by decide +kernel)) (by decide +kernel)
    have w : Seq [weight,digitInput] weight := Seq.top
    have e := (Seq.mp.liftTree makeValue).mp
      (Seq.pair h.first.weak (Seq.pair p.first.weak w.first))
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx t.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [limit,value,weight,digitInput]
    have v : Seq Γ value := Seq.top.weak
    have a : Seq Γ entries := Seq.pair h.first.weak.weak.weak
      (Seq.pair h.second.second.first.weak.weak.weak (Seq.pair o.weak.weak.weak
        (Seq.pair x.second.weak.weak.weak (Seq.pair w.weak.weak (Seq.pair v Seq.top)))))
    have c := (Seq.mp.liftTree newSize).mp a
    exact Seq.witness 137 (Seq.pair c
      (Seq.witness 138 (Seq.pair w.second.weak.weak v.second)))
  exact d.intro.proof

def allowedDigit : Rule (conj (succAt 70 134) (mem 122 70)) (mem 122 134) := by
  let H := conj (succAt 70 134) (mem 122 70)
  have h : Seq [H] H := Seq.top
  have s : Seq [H] (iff (mem 122 134) (le 122 70)) := h.first.inst 122 (by decide +kernel)
  exact (s.second.mp (Seq.intro (Seq.boom h.second.weak Seq.top))).intro.proof

#print axioms write
#print axioms allowedDigit
end LTF.UD1.Radix
