import LTF.C.AtomicClause
import LTF.C.SlotPair

/-!
# Witnesses for the negation and universal quantifier constructors

All terms of the input language are represented by set variables. Only
the two constructor tags are fixed numerals. The numeral derivation
follows the alternating bound names in B.nm and the implication in B.pack.
-/
namespace LTF.C.Hilbert.SyntaxTags
open Formula Ordered OpenB LTF

def label (k : Nat) := OpenB.read (B.ArithGraph.numeral k (15 : Fin 16))
def negCode := ex 15 (conj (label 2) (op 32 15 31))
def allCode := ex 14 (conj (op 14 30 32) (ex 15 (conj (label 4) (op 33 15 14))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def start (x : Nat) := conj (vacuous x) (mem x 6)
private def follow (x y : Nat) := conj (succAt x y) (mem y 6)
private def inductiveSet :=
  conj (ex 4 (start 4)) (all 4 (imp (mem 4 6) (ex 5 (follow 4 5))))
private def number (k x : Nat) := fromB (B.nm k x)
private def found (k x : Nat) := conj (number k x) (mem x 6)
private def slot (x : Nat) := x = 0 ∨ x = 1 ∨ x = 15

private theorem freeNumber (k : Nat) {x y : Nat} (h : y ≠ x) :
    (number k x).occurs y = false := by
  rw [number,← occurs_toB,roundtrip]
  exact B.nm_free k x y h

private theorem freeFound (k : Nat) {x y : Nat} (h : y ≠ x) (s : y ≠ 6) :
    (found k x).occurs y = false := by
  simp [found,conj,occurs,freeNumber k h,h,s]

private theorem unfoldStep (k x : Nat) (h : slot x) :
    number (k+1) x = neg (all (1-x) (imp (number k (1-x)) (neg (succAt (1-x) x)))) := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- The infinite set supplies the actual successor. The preceding number
witness refutes the universal implication occurring under B.pack. -/
private def nextNumber (k x : Nat) (h : slot x) :
    Seq [follow (1-x) x,found k (1-x),inductiveSet] (found (k+1) x) := by
  let Γ := [follow (1-x) x,found k (1-x),inductiveSet]
  have a : Seq Γ (follow (1-x) x) := Seq.top
  have b : Seq Γ (found k (1-x)) := Seq.top.weak
  have d : Seq Γ (number (k+1) x) := by
    rw [unfoldStep k x h]
    let p := all (1-x) (imp (number k (1-x)) (neg (succAt (1-x) x)))
    have t : Seq (p::Γ) p := Seq.top
    exact Seq.deny a.first.weak (t.spec.mp b.first.weak)
  exact Seq.pair d a.second

private def count (k : Nat) : ∀ x, slot x → Seq [inductiveSet] (ex x (found k x)) := by
  induction k with
  | zero =>
    intro x h
    have s : Seq [inductiveSet] inductiveSet := Seq.top
    exact Alpha.convert s.first (by rcases h with rfl | rfl | rfl <;> decide)
  | succ k ih =>
    intro x h
    have s : Seq [inductiveSet] inductiveSet := Seq.top
    have h' : slot (1-x) := by rcases h with rfl | rfl | rfl <;> unfold slot <;> decide
    have ne : x ≠ 1-x := by rcases h with rfl | rfl | rfl <;> decide
    have six : x ≠ 6 := by rcases h with rfl | rfl | rfl <;> decide
    have fr : Fresh x [inductiveSet] := fresh (by rcases h with rfl | rfl | rfl <;> decide)
    have fr' : Fresh (1-x) [inductiveSet] := fresh (by rcases h with rfl | rfl | rfl <;> decide)
    have t : Seq [inductiveSet] (all (1-x) (imp (mem (1-x) 6) (ex x (follow (1-x) x)))) :=
      Alpha.convert s.second (by rcases h with rfl | rfl | rfl <;> decide)
    have d : 1-x ≠ 6 := by omega
    have f : (ex x (found (k+1) x)).occurs (1-x) = false := by
      simp [ex,occurs,freeFound (k+1) (Ne.symm ne) d]
    apply Seq.obtainEx (ih (1-x) h') _ fr' f
    have a : Seq [found k (1-x),inductiveSet] (found k (1-x)) := Seq.top
    exact Seq.obtainEx (t.spec.weak.mp a.second) (Seq.witness x (nextNumber k x h))
      (fr.cons (freeFound k ne six)) (by simp [ex,occurs])

/-- A proof tree for each externally specified tag numeral. -/
def labelExists (k : Nat) : Tree (ex 15 (label k)) := by
  have s : Seq [] (ex 6 inductiveSet) := Seq.ax .infinity
  have v : Seq [inductiveSet] (ex 15 (label k)) := by
    have a : Seq [found k 15,inductiveSet] (found k 15) := Seq.top
    exact Seq.obtainEx (count k 15 (Or.inr (Or.inr rfl))) (Seq.witness 15 a.first)
      (fresh (by decide)) (by simp [ex,occurs])
  have f : (ex 15 (label k)).occurs 6 = false := by
    change (ex 15 (number k 15)).occurs 6 = false
    simp [ex,occurs,freeNumber k (show 6 ≠ 15 by decide)]
  exact (Seq.obtainEx s v (fresh (by decide)) f).proof

private def pairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩

private def negPair : Seq [] (ex 32 (op 32 15 31)) := by
  have d : Seq [] (ex 30 (op 30 15 31)) :=
    (pairs.inst 15 (by decide)).inst 31 (by decide)
  exact Alpha.convert d (by decide)

private def bodyPair : Seq [] (ex 14 (op 14 30 32)) := by
  have d : Seq [] (all 31 (all 32 (ex 14 (op 14 31 32)))) := Alpha.convert pairs (by decide)
  exact (d.inst 30 (by decide)).spec

private def allPair : Seq [] (ex 33 (op 33 15 14)) := by
  have d : Seq [] (ex 30 (op 30 15 14)) :=
    (pairs.inst 15 (by decide)).inst 14 (by decide)
  exact Alpha.convert d (by decide)

/-- Slot 31 is an arbitrary set coding the argument. -/
def negExists : Tree (ex 32 negCode) := by
  have t : Seq [] (ex 15 (label 2)) := ⟨labelExists 2⟩
  have d : Seq [] (ex 32 negCode) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx negPair.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 32 (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))
  exact d.proof

/-- The binder and the body in slots 30 and 32 are both arbitrary. -/
def allExists : Tree (ex 33 allCode) := by
  have t : Seq [] (ex 15 (label 4)) := ⟨labelExists 4⟩
  have d : Seq [] (ex 33 allCode) := by
    apply Seq.obtainEx bodyPair _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx t.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx allPair.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 33 (Seq.witness 14 (Seq.pair Seq.top.weak.weak
      (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))))
  exact d.proof

theorem negPrf : B.Prf .zf (code negExists) (toB (ex 32 negCode)).code = true :=
  checked negExists

theorem allPrf : B.Prf .zf (code allExists) (toB (ex 33 allCode)).code = true :=
  checked allExists

end LTF.C.Hilbert.SyntaxTags
