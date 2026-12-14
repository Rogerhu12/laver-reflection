import LTF.RULES.RankTailAtomic
import LTF.RULES.KeyShape

/-! Atomic source pairs with one actual-value key cannot carry
opposite marks, even at different assignments or challenge bounds.
The proof reads the original Atoms clauses and transfers the two
lookup values by the actual Key.Index relation. No logical table
or new-mask coherence hypothesis is used. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h b k p s u v c d e f key : M}

theorem atomicKeyConflict (first : Mask h b p s) (second : Mask h k u v)
    (shape : ∃ i j, c = atom 0 i j ∨ c = atom 1 i j)
    (left : Key.Graph (num 0) e c key) (right : Key.Graph (num 0) f d key)
    (positive : mark p c e) (negative : mark v d f) : False := by
  obtain ⟨i,j,form | form⟩ := shape
  · subst c
    obtain ⟨ki,kj,rfl,leftI,leftJ⟩ := left.eq
    obtain ⟨x,y,rightShape,rightI,rightJ⟩ := right.outputEq
    obtain ⟨a,readI⟩ := Diagonal.existsLookup e i
    obtain ⟨z,readJ⟩ := Diagonal.existsLookup e j
    have otherI := (Key.Index.reads (Key.Inside.zero e f) leftI rightI a).mp readI
    have otherJ := (Key.Index.reads (Key.Inside.zero e f) leftJ rightJ z).mp readJ
    have yes := (((first _ e (.inl positive)).2.2.1 i j a z readI readJ).1 rfl).1 positive
    exact (((second d f (.inr negative)).2.2.1 x y a z otherI otherJ).1
      rightShape).2 negative yes
  · subst c
    obtain ⟨ki,kj,rfl,leftI,leftJ⟩ := left.mem
    obtain ⟨x,y,rightShape,rightI,rightJ⟩ := right.outputMem
    obtain ⟨a,readI⟩ := Diagonal.existsLookup e i
    obtain ⟨z,readJ⟩ := Diagonal.existsLookup e j
    have otherI := (Key.Index.reads (Key.Inside.zero e f) leftI rightI a).mp readI
    have otherJ := (Key.Index.reads (Key.Inside.zero e f) leftJ rightJ z).mp readJ
    have yes := (((first _ e (.inl positive)).2.2.1 i j a z readI readJ).2 rfl).1 positive
    exact (((second d f (.inr negative)).2.2.1 x y a z otherI otherJ).2
      rightShape).2 negative yes

theorem atomicKeyShape (left : Key.Graph (num 0) e c key)
    (right : Key.Graph (num 0) f d key)
    (shape : ∃ i j, d = atom 0 i j ∨ d = atom 1 i j) :
    ∃ i j, c = atom 0 i j ∨ c = atom 1 i j := by
  obtain ⟨i,j,form | form⟩ := shape
  · subst d
    obtain ⟨ki,kj,rfl,_,_⟩ := right.eq
    obtain ⟨x,y,eq,_,_⟩ := left.outputEq
    exact ⟨x,y,.inl eq⟩
  · subst d
    obtain ⟨ki,kj,rfl,_,_⟩ := right.mem
    obtain ⟨x,y,eq,_,_⟩ := left.outputMem
    exact ⟨x,y,.inr eq⟩

theorem atomicKeyConflictEither (first : Mask h b p s) (second : Mask h k u v)
    (shape : (∃ i j, c = atom 0 i j ∨ c = atom 1 i j) ∨
      (∃ i j, d = atom 0 i j ∨ d = atom 1 i j))
    (left : Key.Graph (num 0) e c key) (right : Key.Graph (num 0) f d key)
    (positive : mark p c e) (negative : mark v d f) : False :=
  atomicKeyConflict first second
    (shape.elim id (atomicKeyShape left right)) left right positive negative

#print axioms atomicKeyConflict
#print axioms atomicKeyConflictEither
end LTF.RULES.RankTail
