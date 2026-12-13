import LTF.UD1.GraphForm

/-! Structural renaming of the literal arithmetic graphs. A free
argument between the low logical names and the first history binder
can be changed throughout the graph without re-evaluating its code. -/
namespace LTF.UD1.GraphMove
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1.Arithmetic
open GraphForm (number db op entry pairs totalAt initial steps graph add mul pow unitAt)

def replace (i j x : Nat) := if x = i then j else x

variable {m i : Nat}

theorem natAt (lo : 8 ≤ i) (j x : Nat) :
    (number x).change i j = number (replace i j x) := by
  have a : 3 ≠ i := by omega
  have b : 4 ≠ i := by omega
  have c : 5 ≠ i := by omega
  have d : 7 ≠ i := by omega
  simp [number,Statement.inductiveAtZero,Statement.successor,iff,conj,change,
    a,b,c,d,replace]

private theorem pairAt (hi : i < m) (j w x y : Nat) :
    (db m w x y).change i j = db m (replace i j w) (replace i j x) (replace i j y) := by
  have a : m ≠ i := by omega
  simp [db,iff,conj,change,a,replace]

private theorem orderedAt (hi : i < m) (j w x y : Nat) :
    (op m w x y).change i j = op m (replace i j w) (replace i j x) (replace i j y) := by
  have a : m ≠ i := by omega
  have b : m+1 ≠ i := by omega
  have c : i < m+2 := by omega
  simp [op,ex,conj,change,pairAt c,a,b,replace]

theorem entryAt (hi : i < m) (j f x y : Nat) :
    (entry m f x y).change i j = entry m (replace i j f) (replace i j x) (replace i j y) := by
  have a : m ≠ i := by omega
  have b : i < m+1 := by omega
  simp [entry,ex,conj,change,orderedAt b,a,replace]

private theorem pairsAt (lo : 8 ≤ i) (hi : i < m) (j f y : Nat) :
    (pairs m f y).change i j = pairs m (replace i j f) (replace i j y) := by
  have a : m ≠ i := by omega
  have b : m+1 ≠ i := by omega
  have c : m+2 ≠ i := by omega
  have d : i < m+3 := by omega
  simp [pairs,ex,conj,change,le,natAt lo,orderedAt d,a,b,c,replace]

private theorem totalAtEq (hi : i < m) (j f y : Nat) :
    (totalAt m f y).change i j = totalAt m (replace i j f) (replace i j y) := by
  have a : m ≠ i := by omega
  have b : m+1 ≠ i := by omega
  have c : m+2 ≠ i := by omega
  have d : i < m+2 := by omega
  have e : i < m+3 := by omega
  simp [totalAt,ex,conj,change,le,entryAt d,entryAt e,a,b,c,replace]

private theorem initialEq (lo : 8 ≤ i) (hi : i < m) (j f : Nat) (p : Formula) :
    (initial m f p).change i j = initial m (replace i j f) (p.change i j) := by
  have a : m ≠ i := by omega
  have b : m+1 ≠ i := by omega
  have c : 7 ≠ i := by omega
  have d : i < m+2 := by omega
  simp [initial,ex,conj,change,vacuous,entryAt d,a,b,c,replace]

private theorem stepsEq (lo : 8 ≤ i) (hi : i < m) (j f y : Nat) (p : Formula) :
    (steps m f y p).change i j =
      steps m (replace i j f) (replace i j y) (p.change i j) := by
  have a : m ≠ i := by omega
  have b : m+1 ≠ i := by omega
  have c : m+2 ≠ i := by omega
  have d : m+3 ≠ i := by omega
  have e : i < m+3 := by omega
  have k : i < m+4 := by omega
  have g : 7 ≠ i := by omega
  simp [steps,succAt,iff,conj,change,entryAt e,entryAt k,a,b,c,d,g,replace]

theorem graphEq (lo : 8 ≤ i) (hi : i < m) (j x y z : Nat) (base step : Formula) :
    (graph m x y z base step).change i j =
      graph m (replace i j x) (replace i j y) (replace i j z)
        (base.change i j) (step.change i j) := by
  have a : m ≠ i := by omega
  have b : i < m+1 := by omega
  simp [graph,ex,conj,change,natAt lo,pairsAt lo b,totalAtEq b,initialEq lo b,
    stepsEq lo b,entryAt b,a,replace]

theorem addEq (lo : 8 ≤ i) (hi : i < m) (j x y z : Nat) :
    (add m x y z).change i j = add m (replace i j x) (replace i j y) (replace i j z) := by
  have a : m+2 ≠ i := by omega
  have b : m+3 ≠ i := by omega
  have c : m+4 ≠ i := by omega
  have d : 7 ≠ i := by omega
  simp [add,graphEq lo hi,change,succAt,iff,conj,a,b,c,d,replace]

theorem mulEq (lo : 8 ≤ i) (hi : i < m) (j x y z : Nat) :
    (mul m x y z).change i j = mul m (replace i j x) (replace i j y) (replace i j z) := by
  have a : m+2 ≠ i := by omega
  have b : m+3 ≠ i := by omega
  have c : m+4 ≠ i := by omega
  have d : 7 ≠ i := by omega
  have e : i < m+5 := by omega
  simp [mul,graphEq lo hi,addEq lo e,change,vacuous,a,b,c,d,replace]

theorem powEq (lo : 8 ≤ i) (hi : i < m) (j x y z : Nat) :
    (pow m x y z).change i j = pow m (replace i j x) (replace i j y) (replace i j z) := by
  have a : m+2 ≠ i := by omega
  have b : m+3 ≠ i := by omega
  have c : m+4 ≠ i := by omega
  have d : 7 ≠ i := by omega
  have e : i < m+5 := by omega
  have f : 0 ≠ i := by omega
  simp [pow,graphEq lo hi,mulEq lo e,change,unitAt,vacuous,succAt,iff,conj,
    a,b,c,d,f,replace]

#print axioms addEq
#print axioms mulEq
#print axioms powEq

end LTF.UD1.GraphMove
