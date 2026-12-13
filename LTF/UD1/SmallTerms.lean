import LTF.UD1.AddOne

/-! D10. The temporary graphs appearing in the small-code atom,
with the high slots of the input used as the actual witnesses. -/
namespace LTF.UD1.Small
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

/-- Introduce at the named object, respecting every binder of the matrix. -/
def atName {Γ : List Formula} {p : Formula} {i : Nat} (x : Nat)
    (s : p.allowed i x = true) (h : Seq Γ (p.change i x)) : Seq Γ (ex i p) := by
  have n : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (n.inst x s)

def atNames {Γ : List Formula} {p : Formula} {i j : Nat} (x y : Nat)
    (n : j ≠ i) (s : (ex j p).allowed i x = true) (t : (p.change i x).allowed j y = true)
    (h : Seq Γ ((p.change i x).change j y)) : Seq Γ (ex i (ex j p)) := by
  apply atName x s
  have k : (ex j p).change i x = ex j (p.change i x) := by simp [ex,change,n]
  rw [k]
  exact atName y t h

def eval (i j : Nat) (a b c : Formula) := ex i (ex j (conj a (conj b c)))
def levelGraph (z : Fin 11) := OpenB.read (B.ArithGraph.exponentiation (9 : Fin 11) 10 z)
def two := OpenB.read (B.ArithGraph.numeral 2 (9 : Fin 11))
def sizeAt (z : Fin 11) := eval 9 10 two (eq 1 10) (levelGraph z)
def addGraph := OpenB.read (B.ArithGraph.addition (7 : Fin 9) 8 5)
def mulGraph := OpenB.read (B.ArithGraph.multiplication (7 : Fin 9) 8 6)
def powGraph := OpenB.read (B.ArithGraph.exponentiation (5 : Fin 7) 6 4)
def unit := OpenB.read (B.ArithGraph.numeral 1 (8 : Fin 9))
def radix := eval 7 8 (sizeAt 7) unit addGraph
def square := eval 7 8 (sizeAt 7) (sizeAt 8) mulGraph
def limit := eval 5 6 radix square powGraph
def atom := eval 3 4 (eq 2 3) limit (mem 3 4)

example : atom = Readout.Witness.smallCode := rfl

def fixedPower := OpenB.read (B.ArithGraph.exponentiation (158 : Fin 160) 1 70)
def fixedAdd := AddOne.add 70 134
def fixedMul := OpenB.read (B.ArithGraph.multiplication (70 : Fin 160) 70 135)
def fixedLimit := OpenB.read (B.ArithGraph.exponentiation (134 : Fin 160) 135 136)

/-- Slots in the right hand side are substituted in the order of
the surrounding binders. All internal temporary names remain local. -/
def levelTarget := (((levelGraph 7).change 7 70).change 9 158).change 10 1
def addTarget := ((addGraph.change 5 134).change 7 70).change 8 124
def mulTarget := ((mulGraph.change 6 135).change 7 70).change 8 70
def limitTarget := ((powGraph.change 4 136).change 5 134).change 6 135

structure Conversions where
  level : Rule fixedPower levelTarget
  add : Rule fixedAdd addTarget
  mul : Rule fixedMul mulTarget
  power : Rule fixedLimit limitTarget

/-- A single computation of the size supplies both operands of the square. -/
def levelValue (a : Conversions) : Rule (pow2 1 70) ((sizeAt 7).change 7 70) := by
  let v := conj (OpenB.read (B.ArithGraph.numeral 2 (158 : Fin 160))) fixedPower
  have h : Seq [v] v := Seq.top
  have p := (Seq.mp.liftTree a.level).mp h.second
  have k : Seq [v] ((sizeAt 7).change 7 70) := by
    apply atNames (i:=9) (j:=10)
      (p:=(conj two (conj (eq 1 10) (levelGraph 7))).change 7 70) 158 1
      (by decide) (by decide) (by decide)
    exact Seq.pair h.first (Seq.pair (Seq.ax (.refl 1)) p)
  exact forgetOne 158 (by decide) k.intro.proof

private def forRadix := conj ((sizeAt 7).change 7 70) (conj one fixedAdd)
def radixValue (a : Conversions) : Rule forRadix (radix.change 5 134) := by
  have h : Seq [forRadix] forRadix := Seq.top
  have p := (Seq.mp.liftTree a.add).mp h.second.second
  have k : Seq [forRadix] (radix.change 5 134) := by
    apply atNames (i:=7) (j:=8)
      (p:=(conj (sizeAt 7) (conj unit addGraph)).change 5 134) 70 124
      (by decide) (by decide) (by decide)
    exact Seq.pair h.first (Seq.pair h.second.first p)
  exact k.intro.proof

private def forSquare := conj ((sizeAt 7).change 7 70) fixedMul
def squareValue (a : Conversions) : Rule forSquare (square.change 6 135) := by
  have h : Seq [forSquare] forSquare := Seq.top
  have p := (Seq.mp.liftTree a.mul).mp h.second
  have k : Seq [forSquare] (square.change 6 135) := by
    apply atNames (i:=7) (j:=8)
      (p:=(conj (sizeAt 7) (conj (sizeAt 8) mulGraph)).change 6 135) 70 70
      (by decide) (by decide) (by decide)
    exact Seq.pair h.first (Seq.pair h.first p)
  exact k.intro.proof

private def forLimit := conj (radix.change 5 134) (conj (square.change 6 135) fixedLimit)
def limitValue (a : Conversions) : Rule forLimit (limit.change 4 136) := by
  have h : Seq [forLimit] forLimit := Seq.top
  have p := (Seq.mp.liftTree a.power).mp h.second.second
  have k : Seq [forLimit] (limit.change 4 136) := by
    apply atNames (i:=5) (j:=6)
      (p:=(conj radix (conj square powGraph)).change 4 136) 134 135
      (by decide) (by decide) (by decide)
    exact Seq.pair h.first (Seq.pair h.second.first p)
  exact k.intro.proof

def introduce : Rule (conj (limit.change 4 136) (mem 2 136)) Readout.Witness.smallCode := by
  let t := conj (limit.change 4 136) (mem 2 136)
  have h : Seq [t] t := Seq.top
  have k : Seq [t] atom := by
    apply atNames (i:=3) (j:=4)
      (p:=conj (eq 2 3) (conj limit (mem 3 4))) 2 136
      (by decide) (by decide) (by decide)
    exact Seq.pair (Seq.ax (.refl 2)) h
  exact k.intro.proof

end LTF.UD1.Small
