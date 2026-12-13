import LTF.UD1.PowerStep
import LTF.UD1.MulGap
import LTF.UD1.Scale
import LTF.UD1.PackingPrefix

/-! D08. For an old code r below s = B^n and a digit x below B,
the new code r+s*x is below s*B. All three operations below refer
to concrete histories and the final bound uses the same s. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Radix
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh give)


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def productBounds := conj addLaw (conj (mem 2 136) (conj (mem 122 134)
  (conj (mul 136 122 138) (mul 136 134 133))))

private def compared := conj productBounds (add 2 138 137)
private def scaled := conj addLaw (conj (mem 2 136) (conj (mem 122 134)
  (conj (mul 136 122 138) (conj (mul 136 134 133) (AddBlocks.add 2 138 137)))))

private def prepare : Rule compared scaled := by
  have h : Seq [compared] compared := Seq.top
  have a : Seq [compared] (imp (add 2 138 137) (AddBlocks.add 2 138 137)) :=
    exactAt ((((Seq.mp.liftTree Scale.liftAdd).inst 2 (by decide +kernel)).inst 138 (by decide +kernel)).inst 137 (by decide +kernel)) (by decide +kernel)
  have t := h.first.second.second
  exact (Seq.pair h.first.first (Seq.pair h.first.second.first
    (Seq.pair t.first (Seq.pair t.second.first
      (Seq.pair t.second.second (a.mp h.second)))))).intro.proof

private def changeProducts : Tree (all 139 (all 143 (all 151
    (imp (conj addLaw (conj (mem 139 136) (conj (mem 122 134)
      (conj (mul 136 122 143) (conj (mul 136 134 133) (AddBlocks.add 139 143 151))))))
      (mem 151 133))))) := by
  have t := Tree.generalize 140 (Tree.generalize 145 (Tree.generalize 141
    (Tree.generalize 142 (Tree.generalize 139 (Tree.generalize 143
      (Tree.generalize 151 MulGap.derive))))))
  have u : Seq [] (all 140 (all 145 (all 141 (all 142 (all 139
      (all 143 (all 151 (imp MulGap.situation (mem 151 142))))))))) := ⟨t⟩
  exact (exactAt ((((u.inst 136 (by decide +kernel)).inst 122 (by decide +kernel)).inst 134 (by decide +kernel)).inst
    133 (by decide +kernel)) (by decide +kernel)).proof

private def changeCode : Rule scaled (mem 137 133) := by
  have t : Seq [] (imp scaled (mem 137 133)) :=
    exactAt ((((Seq.mp.liftTree changeProducts).inst 2 (by decide +kernel)).inst 138
      (by decide +kernel)).inst 137 (by decide +kernel)) (by decide +kernel)
  exact t.proof

def strict : Rule compared (mem 137 133) := cut prepare changeCode

def old := conj (eq 139 4)
  (conj (succAt 70 134) (conj PackingPrefix.power (mem 2 136)))

def previous : Rule old (pow 134 4 136) := by
  have h : Seq [old] old := Seq.top
  have p : Seq [old] (pow 134 4 136) :=
    exactAt (eqMove h.first h.second.second.first (by decide +kernel)) (by decide +kernel)
  exact p.intro.proof

def scaleNatural : Rule old (nat 136) := by
  have t : Seq [old] (imp (pow 134 4 136) (N 136)) :=
    exactAt (((Seq.mp.liftTree (Tree.generalize 140 (Tree.generalize 139
      naturalValue))).inst 134 (by decide +kernel)).inst 136 (by decide +kernel)) (by decide +kernel)
  have u : Seq [old] (nat 136) :=
    Alpha.convert (t.mp ((Seq.mp.liftTree previous).mp Seq.top)) (by decide +kernel)
  exact u.intro.proof

def nextPower : Rule (step 134 136 133) (pow 134 5 133) := by
  have t : Seq [] (imp (step 134 136 133) (pow 134 5 133)) :=
    exactAt ((((Seq.mp.liftTree (Tree.generalize 140 (Tree.generalize 139 (Tree.generalize 142
      powerStep)))).inst 134 (by decide +kernel)).inst 136 (by decide +kernel)).inst 133 (by decide +kernel)) (by decide +kernel)
  exact t.proof

private def proofAt := conj (succAt 70 134)
  (conj (pow 134 5 133) (mem 137 133))
private def resultAt := conj (eq 139 5) (conj (succAt 70 134)
  (conj PackingPrefix.power (mem 137 136)))

private def newLimit : Rule proofAt ((PackingPrefix.limitAt 5).change 2 137) := by
  have h : Seq [proofAt] proofAt := Seq.top
  have w : Seq [proofAt] (ex 136 (conj (eq 5 5) (conj (succAt 70 134)
      (conj (pow 134 5 136) (mem 137 136))))) :=
    give 133 (Seq.pair (Seq.ax (.refl 5)) h) (by decide +kernel) (by decide +kernel)
  have u : Seq [proofAt] (ex 139 (ex 136 resultAt)) :=
    give 5 w (by decide +kernel) (by decide +kernel)
  have d : Seq [proofAt] ((PackingPrefix.limitAt 5).change 2 137) :=
    exactAt (Seq.witness 134 u) (by decide +kernel)
  exact d.intro.proof

def weight := conj (nat 138) (mul 136 122 138)
def value := conj (nat 137) (add 2 138 137)
def limit := conj (nat 133) (mul 136 134 133)
def entries := conj addLaw (conj (succAt 4 5) (conj old
  (conj (mem 122 134) (conj weight (conj value limit)))))

def newSize : Rule entries ((PackingPrefix.sizedAt 5).change 2 137) := by
  have h : Seq [entries] entries := Seq.top
  have o := h.second.second.first
  have a := h.second.second.second
  have v := a.second.second.first
  have e := a.second.second.second
  have p := (Seq.mp.liftTree previous).mp o
  have t := (Seq.mp.liftTree nextPower).mp (Seq.pair h.second.first (Seq.pair p e))
  have w : Seq [entries] compared := Seq.pair
    (Seq.pair h.first (Seq.pair o.second.second.second
      (Seq.pair a.first (Seq.pair a.second.first.second e.second)))) v.second
  have m := (Seq.mp.liftTree strict).mp w
  have b := (Seq.mp.liftTree newLimit).mp (Seq.pair o.second.first (Seq.pair t m))
  have n : Seq [entries] (N 137) := Alpha.convert v.first (by decide +kernel)
  exact (Seq.pair n b).intro.proof

#print axioms strict
#print axioms newSize

end LTF.UD1.Radix
