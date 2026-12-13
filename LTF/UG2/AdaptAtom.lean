import LTF.UG2.Alphabet
import LTF.UG2.TupleAtom
import LTF.UG2.ChangeName

/-! G18. Instantiate the two atomic clauses at arbitrary encoded
indices and high external names. All four substitutions avoid the
binders of the graph presentations, even for coincident coordinates. -/
namespace LTF.UG2.AdaptAtom
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open EntryCanon (query)
open Alphabet (key)
open TupleAtom (atom)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def matrix (r : Nat → Nat → Formula) (s v x y a b : Nat) :=
  imp (AtomicClause.maps s 6 v) (imp (query s a x) (imp (query s b y)
    (iff (atom r s a b) (r x y))))

def test (r : Nat → Nat → Formula) (s v x y i j : Nat) :=
  matrix r s v x y (key i) (key j)

private theorem safe {r : Nat → Nat → Formula} (hr : r = eq ∨ r = mem)
    {s v x y a b t z : Nat} (hz : 300 ≤ z) :
    (matrix r s v x y a b).allowed t z = true := by
  have a₁ : 16 ≠ z := by omega
  have a₂ : 17 ≠ z := by omega
  have a₃ : 18 ≠ z := by omega
  have a₄ : 19 ≠ z := by omega
  have a₅ : 36 ≠ z := by omega
  have a₆ : 37 ≠ z := by omega
  have a₇ : 38 ≠ z := by omega
  have a₈ : 220 ≠ z := by omega
  have a₉ : 221 ≠ z := by omega
  rcases hr with rfl | rfl <;>
    simp [matrix,AtomicClause.maps,Coordinate.total,query,Ordered.op,Restriction.unordered,
      atom,conj,ex,iff,allowed,bne,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉]

private def inst {r : Nat → Nat → Formula} (hr : r = eq ∨ r = mem)
    {s v x y a b : Nat} (p : Tree (matrix r s v x y a b)) (t z : Nat)
    (ht : t = 222 ∨ t = 223 ∨ t = 224 ∨ t = 225) (hz : 300 ≤ z) :
    Tree (matrix r (if s = t then z else s) (if v = t then z else v)
      (if x = t then z else x) (if y = t then z else y)
      (if a = t then z else a) (if b = t then z else b)) := by
  have w : Seq [] (all t (matrix r s v x y a b)) := ⟨.generalize t p⟩
  have d := (w.inst z (safe hr hz)).proof
  have e : (matrix r s v x y a b).change t z =
      matrix r (if s = t then z else s) (if v = t then z else v)
        (if x = t then z else x) (if y = t then z else y)
        (if a = t then z else a) (if b = t then z else b) := by
    rcases ht with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> rfl
  exact e ▸ d

private def basic {r : Nat → Nat → Formula} (hr : r = eq ∨ r = mem)
    (p : Tree (matrix r 210 3 224 225 222 223)) (s v : Nat) (hs : s = 210 ∨ s = 211)
    (hv : v = 3 ∨ v = 4) : Tree (matrix r s v 224 225 222 223) := by
  have d : Seq [] (all 210 (all 3 (matrix r 210 3 224 225 222 223))) := ⟨.generalize 210 (.generalize 3 p)⟩
  have a : (all 3 (matrix r 210 3 224 225 222 223)).allowed 210 s = true := by
    rcases hs with rfl | rfl <;> rcases hr with rfl | rfl <;> rfl
  have b : ((matrix r 210 3 224 225 222 223).change 210 s).allowed 3 v = true := by
    rcases hs with rfl | rfl <;> rcases hv with rfl | rfl <;>
      rcases hr with rfl | rfl <;> rfl
  have e : ((matrix r 210 3 224 225 222 223).change 210 s).change 3 v =
      matrix r s v 224 225 222 223 := by
    rcases hs with rfl | rfl <;> rcases hv with rfl | rfl <;>
      rcases hr with rfl | rfl <;> rfl
  have q : Seq [] (all 3 ((matrix r 210 3 224 225 222 223).change 210 s)) := d.inst s a
  exact e ▸ (q.inst v b).proof

private def adapt {r : Nat → Nat → Formula} (hr : r = eq ∨ r = mem)
    (p : Tree (matrix r 210 3 224 225 222 223)) (s v x y i j : Nat)
    (hs : s = 210 ∨ s = 211) (hv : v = 3 ∨ v = 4) (hx : 500 ≤ x) (hy : 500 ≤ y) :
    Tree (test r s v x y i j) := by
  have hi : 300 ≤ key i := by unfold key; omega
  have hj : 300 ≤ key j := by unfold key; omega
  have h := basic hr p s v hs hv
  have a : Tree (matrix r s v 224 225 (key i) 223) := by
    simpa [show s ≠ 222 by omega,show v ≠ 222 by omega] using
      inst hr h 222 (key i) (by decide) hi
  have b : Tree (matrix r s v 224 225 (key i) (key j)) := by
    simpa [show s ≠ 223 by omega,show v ≠ 223 by omega,show key i ≠ 223 by omega] using
      inst hr a 223 (key j) (by decide) hj
  have c : Tree (matrix r s v x 225 (key i) (key j)) := by
    simpa [show s ≠ 224 by omega,show v ≠ 224 by omega,show key i ≠ 224 by omega,
      show key j ≠ 224 by omega] using inst hr b 224 x (by decide) (by omega)
  simpa [test,show s ≠ 225 by omega,show v ≠ 225 by omega,show key i ≠ 225 by omega,
    show key j ≠ 225 by omega,show x ≠ 225 by omega] using inst hr c 225 y (by decide) (by omega)

def equals (s v x y i j : Nat) :
    (s = 210 ∨ s = 211) → (v = 3 ∨ v = 4) → 500 ≤ x → 500 ≤ y → Tree (test eq s v x y i j) :=
  adapt (Or.inl rfl) TupleAtom.equals s v x y i j

def contains (s v x y i j : Nat) :
    (s = 210 ∨ s = 211) → (v = 3 ∨ v = 4) → 500 ≤ x → 500 ≤ y → Tree (test mem s v x y i j) :=
  adapt (Or.inr rfl) TupleAtom.contains s v x y i j

end LTF.UG2.AdaptAtom