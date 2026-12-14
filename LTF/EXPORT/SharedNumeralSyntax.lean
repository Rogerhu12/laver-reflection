import LTF.EXPORT.SharedTermSyntax
import LTF.EXPORT.SharedOperations
import LTF.C.SyntaxTags

/-! Finite numeral leaves as actual pure-ZF trees. The external numeral
index controls the finite syntax tree; every set variable remains an
object-language variable. No interpretation of a standard number is used
as an inference rule. -/
namespace LTF.EXPORT.Shared.Numerals
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index
open LTF.EXPORT.SchemeBody

def formal (k x : Nat) : Formula := fromB (LTF.B.nm k x)

def empty (x i : Nat) : Formula := all i (neg (mem i x))

def successor (x y i : Nat) : Formula :=
  all i (iff (mem i y) (imp (neg (mem i x)) (eq i x)))

def value : Nat → Nat → Formula
  | 0,x => empty x (x+1)
  | k+1,x => ex (x+1) (conj (value k (x+1)) (successor (x+1) x (x+2)))

private def compactValue : Nat → Nat → Formula
  | 0,x => empty x (x+1)
  | k+1,x => neg (all (x+1)
      (imp (compactValue k (x+1)) (neg (successor (x+1) x (x+2)))))

/-- The bound-name-free index tree has just one free index. -/
private def normal : Nat → Nat → Formula
  | 0,v => empty (v+1) 0
  | k+1,v => neg (all 0 (imp (normal k 0) (neg (successor 1 (v+2) 0))))

private theorem emptyIndices (σ : Nat → Nat) (x i : Nat) (different : x ≠ i) :
    indices σ (empty x i) = empty (σ x+1) 0 := by
  simp [empty,indices,atBinder,different]

private theorem successorIndices (σ : Nat → Nat) (x y i : Nat)
    (left : x ≠ i) (right : y ≠ i) :
    indices σ (successor x y i) = successor (σ x+1) (σ y+1) 0 := by
  simp [successor,Formula.iff,conj,indices,atBinder,left,right]

private theorem oldEmptyIndices (σ : Nat → Nat) (x : Nat) :
    indices σ (fromB (LTF.B.emptyAt x)) = empty (σ x+1) 0 := by
  change indices σ (empty x (if x = 7 then 8 else 7)) = _
  apply emptyIndices
  by_cases h : x = 7
  · subst x
    decide
  · simp [h]

private theorem oldSuccessorIndices (σ : Nat → Nat) (x y : Nat) :
    indices σ (fromB (LTF.B.succAt x y)) = successor (σ x+1) (σ y+1) 0 := by
  change indices σ (successor x y (if x = 7 ∨ y = 7 then x+y+8 else 7)) = _
  apply successorIndices
  · by_cases h : x = 7 ∨ y = 7
    · simp only [if_pos h]
      omega
    · simp only [if_neg h]
      exact fun e => h (.inl e)
  · by_cases h : x = 7 ∨ y = 7
    · simp only [if_pos h]
      omega
    · simp only [if_neg h]
      exact fun e => h (.inr e)

theorem formalZero (x : Nat) : formal 0 x = fromB (LTF.B.emptyAt x) := rfl

theorem formalSucc (k x : Nat) :
    formal (k+1) x = neg (all (1-x)
      (imp (formal k (1-x)) (neg (fromB (LTF.B.succAt (1-x) x))))) := rfl

private theorem formalIndices (k x : Nat) (σ : Nat → Nat) :
    indices σ (formal k x) = normal k (σ x) := by
  induction k generalizing x σ with
  | zero => exact oldEmptyIndices σ x
  | succ k ih =>
    have different : x ≠ 1-x := by omega
    rw [formalSucc]
    change neg (all 0 (imp (indices (atBinder (1-x) σ) (formal k (1-x)))
      (neg (indices (atBinder (1-x) σ) (fromB (LTF.B.succAt (1-x) x)))))) = _
    rw [ih,oldSuccessorIndices]
    simp only [atBinder,if_pos rfl,if_neg different]
    rfl

private theorem compactIndices (k x : Nat) (σ : Nat → Nat) :
    indices σ (compactValue k x) = normal k (σ x) := by
  induction k generalizing x σ with
  | zero => exact emptyIndices σ x (x+1) (by omega)
  | succ k ih =>
    have a : x+1 ≠ x+2 := by omega
    have b : x ≠ x+2 := by omega
    have c : x ≠ x+1 := by omega
    change neg (all 0 (imp (indices (atBinder (x+1) σ) (compactValue k (x+1)))
      (neg (indices (atBinder (x+1) σ) (successor (x+1) x (x+2)))))) = _
    rw [ih,successorIndices _ _ _ _ a b]
    simp only [atBinder,if_pos rfl,if_neg c]
    rfl

private def compactPair (i : Nat) (p q : Formula) :
    Convert (neg (all i (imp p (neg q)))) (ex i (conj p q)) := by
  refine ⟨SchemeBody.compact i p q,?_⟩
  let a := imp p (neg q)
  have yes : Seq [neg a,a] a := Seq.top.weak
  have no : Seq [neg a,a] (neg a) := Seq.top
  have double : Arrow a (neg (neg a)) := (Seq.deny yes no).intro.proof
  exact SchemeBody.negate (SchemeBody.under i double)

private def expand (k x : Nat) : Convert (compactValue k x) (value k x) := by
  induction k generalizing x with
  | zero => exact Convert.refl _
  | succ k ih =>
    exact (compactPair (x+1) (compactValue k (x+1)) (successor (x+1) x (x+2))).chain
      (((ih (x+1)).pair (Convert.refl (successor (x+1) x (x+2)))).existsAt (x+1))

theorem sameIndices (k x y : Nat) (σ τ : Nat → Nat) (same : σ x = τ y) :
    indices σ (formal k x) = indices τ (formal k y) :=
  (formalIndices k x σ).trans ((congrArg (normal k) same).trans (formalIndices k y τ).symm)

theorem uniqueIndices (k x y : Nat) (different : x ≠ y) :
    indices id (all 0 (all 1 (imp (formal k 0) (imp (formal k 1) (eq 0 1))))) =
      indices id (all x (all y (imp (formal k x) (imp (formal k y) (eq x y))))) := by
  simp [indices,formalIndices,atBinder,different,Ne.symm different]

def opened (k x i : Nat) : Formula :=
  ex i (conj (formal k i) (fromB (LTF.B.succAt i x)))

/-- A successor numeral can be opened at any name distinct from its
output, including a name fresh for a surrounding finite context. -/
def stepConversion (k x i : Nat) (different : i ≠ x) :
    Convert (formal (k+1) x) (opened k x i) := by
  let p := neg (all i (imp (formal k i) (neg (fromB (LTF.B.succAt i x)))))
  have e : indices id (formal (k+1) x) = indices id p := by
    rw [formalIndices]
    change normal (k+1) (id x) = neg (all 0
      (imp (indices (atBinder i id) (formal k i))
        (neg (indices (atBinder i id) (fromB (LTF.B.succAt i x))))))
    rw [formalIndices,oldSuccessorIndices]
    simp only [atBinder,if_pos rfl,if_neg (Ne.symm different)]
    rfl
  exact (Convert.mk (sound e) (sound e.symm)).chain
    (compactPair i (formal k i) (fromB (LTF.B.succAt i x)))

/-- Alternating numeral names and increasing graph names are related
by alpha conversion followed by the actual double-negation proof. -/
def conversion (k x : Nat) : Convert (formal k x) (value k x) := by
  have e : indices id (formal k x) = indices id (compactValue k x) :=
    (formalIndices k x id).trans (compactIndices k x id).symm
  exact (Convert.mk (sound e) (sound e.symm)).chain (expand k x)

theorem formalValue_eq {n : Nat} (r d k x : Nat) :
    Shared.formalValue r d (.num k : Laver.Arith.Term n) x = formal k x := rfl

theorem sharedValue_eq {n : Nat} (r d k x : Nat) :
    Shared.sharedValue r d (.num k : Laver.Arith.Term n) x = value k x := by
  change fromB (Shared.term r d (LTF.A.Tm.num k : LTF.A.Tm n) x) = value k x
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change ex (x+1) (conj (fromB (Shared.term r d (LTF.A.Tm.num k) (x+1)))
      (successor (x+1) x (x+2))) = _
    rw [ih]
    rfl

def compare {n : Nat} (c : Formula) (r d k x : Nat) :
    Contexts.Both c (Shared.formalValue r d (.num k : Laver.Arith.Term n) x)
      (Shared.sharedValue r d (.num k : Laver.Arith.Term n) x) := by
  rw [formalValue_eq,sharedValue_eq]
  exact ⟨Contexts.Under.weaken (conversion k x).toTarget c,
    Contexts.Under.weaken (conversion k x).toSource c⟩

/-- The original Infinity proof supplies the finite numeral. Alpha
conversion changes only its bound output name. -/
def existence (k x : Nat) : Tree (ex x (formal k x)) := by
  have source : Tree (ex 15 (formal k 15)) := SyntaxTags.labelExists k
  have e : indices id (ex 15 (formal k 15)) = indices id (ex x (formal k x)) := by
    have bound (y : Nat) : atBinder y id y = 0 := by simp [atBinder]
    simp only [ex,indices,formalIndices,bound]
  exact Tree.mp (sound e) source

def sharedExistence (k x : Nat) : Tree (ex x (value k x)) :=
  Tree.mp (SchemeBody.underEx x (conversion k x).toTarget) (existence k x)

theorem outside (k x y : Nat) (different : y ≠ x) :
    (formal k x).occurs y = false := by
  rw [formal,← occurs_toB,roundtrip]
  exact LTF.B.nm_free k x y different

#print axioms conversion
#print axioms compare
#print axioms existence
#print axioms sharedExistence
end LTF.EXPORT.Shared.Numerals
