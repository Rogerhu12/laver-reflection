import LTF.UD1.GraphMove

/-! Read one arithmetic node at its source scope and expose it as
a formula with three external names. The arithmetic operation is still
the literal B graph. All three local names can now be reused at a
different scope, even if the original node used names above 160. -/
namespace LTF.UD1.GraphLink
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphMove (replace)
open OpenB (read)

inductive Kind where
  | plus | times | power

def raw : Kind → B.ArithGraph.Ternary
  | .plus => B.ArithGraph.addition
  | .times => B.ArithGraph.multiplication
  | .power => B.ArithGraph.exponentiation

def atScope : Kind → Nat → Nat → Nat → Nat → Formula
  | .plus => GraphForm.add
  | .times => GraphForm.mul
  | .power => GraphForm.pow

theorem literal {m : Nat} (k : Kind) (x y z : Fin m) (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) :
    read (raw k x y z) = atScope k m x.val y.val z.val := by
  cases k
  · exact GraphForm.addEq x y z hx hy
  · exact GraphForm.mulEq x y z hx hy
  · exact GraphForm.powEq x y z hx hy

theorem move {m i : Nat} (k : Kind) (lo : 8 ≤ i) (hi : i < m) (j x y z : Nat) :
    (atScope k m x y z).change i j =
      atScope k m (replace i j x) (replace i j y) (replace i j z) := by
  cases k
  · exact GraphMove.addEq lo hi j x y z
  · exact GraphMove.mulEq lo hi j x y z
  · exact GraphMove.powEq lo hi j x y z

def canonical (k : Kind) (m : Nat) := atScope k m 140 141 142
def edge (k : Kind) (x y z : Nat) :=
  all 140 (imp (eq x 140) (all 141 (imp (eq y 141)
    (all 142 (imp (eq z 142) (canonical k 160))))))

def clear (k : Kind) (m x y z : Nat) :=
  !(atScope k m x y z).occurs 140 && !(atScope k m x y z).occurs 141 &&
  !(atScope k m x y z).occurs 142 && (atScope k m x y z).allowed x 140 &&
  (atScope k m 140 y z).allowed y 141 && (atScope k m 140 141 z).allowed z 142

def indices (m x y z : Nat) := 143 ≤ x ∧ 143 ≤ y ∧ 143 ≤ z ∧
  x < m ∧ y < m ∧ z < m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

variable {k : Kind} {m x y z : Nat}

def expose (down : Rule (canonical k m) (canonical k 160))
    (names : indices m x y z) (safe : clear k m x y z = true) :
    Rule (atScope k m x y z) (edge k x y z) := by
  unfold indices at names
  simp only [clear,Bool.and_eq_true,Bool.not_eq_true'] at safe
  obtain ⟨⟨⟨⟨⟨f,g⟩,h⟩,a⟩,b⟩,c⟩ := safe
  let H := atScope k m x y z
  let Γ := [eq z 142,eq y 141,eq x 140,H]
  have q : Seq Γ H := Seq.top.weak.weak.weak
  have t : Seq Γ (eq x 140) := Seq.top.weak.weak
  have u : Seq Γ (eq y 141) := Seq.top.weak
  have v : Seq Γ (eq z 142) := Seq.top
  have e : Seq Γ (atScope k m 140 y z) := by
    have d := eqMove t q a
    have ey : y ≠ x := by omega
    have ez : z ≠ x := by omega
    simpa [H,move (m:=m) (i:=x) k (by omega) (by omega),replace,ey,ez] using d
  have r : Seq Γ (atScope k m 140 141 z) := by
    have d := eqMove u e b
    have ex : 140 ≠ y := by omega
    have ez : z ≠ y := by omega
    simpa [move (m:=m) (i:=y) k (by omega) (by omega),replace,ex,ez] using d
  have s : Seq Γ (canonical k m) := by
    have d := eqMove v r c
    have ex : 140 ≠ z := by omega
    have ey : 141 ≠ z := by omega
    simpa [canonical,move (m:=m) (i:=z) k (by omega) (by omega),replace,ex,ey] using d
  have i := (Seq.mp.liftTree down).mp s
  have j := Seq.gen 142 i.intro (by
    have ex : 142 ≠ x := by omega
    have ey : 142 ≠ y := by omega
    simp [Fresh,H,occurs,h,ex,ey])
  have l := Seq.gen 141 j.intro (by
    have ex : 141 ≠ x := by omega
    simp [Fresh,H,occurs,g,ex])
  exact (Seq.gen 140 l.intro (by simp [Fresh,H,f])).intro.proof

def readNode {a b c : Fin m} (down : Rule (canonical k m) (canonical k 160))
    (names : indices m a.val b.val c.val) (safe : clear k m a.val b.val c.val = true) :
    Rule (read (raw k a b c)) (edge k a.val b.val c.val) := by
  have h := names
  unfold indices at h
  rw [literal k a b c (by omega) (by omega)]
  exact expose down names safe

#print axioms readNode

end LTF.UD1.GraphLink
