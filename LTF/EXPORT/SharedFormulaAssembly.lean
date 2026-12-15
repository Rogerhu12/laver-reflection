import LTF.EXPORT.SharedFormulaSyntax
import LTF.EXPORT.SharedBounded

/-! Recursive assembly of the complete bounded matrix and its leading
existentials. Data records only term-graph proofs, natural-guard
comparisons and syntactic name certificates at the actual nodes. -/
namespace LTF.EXPORT.Shared
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term BForm)
open Contexts

inductive MatrixData (r : Nat) : {n : Nat} → Nat → BForm n → Type where
  | equality {n d : Nat} {t u : Term n}
      (left : Both (Environment.context r d) (formalValue r d t d) (sharedValue r d t d))
      (right : Both (Environment.context r d) (formalValue r d u (d+1)) (sharedValue r d u (d+1)))
      (fresh : (Environment.context r d).occurs d = false)
      (next : (Environment.context r d).occurs (d+1) = false) :
      MatrixData r d (.eq t u)
  | membership {n d : Nat} {t u : Term n}
      (left : Both (Environment.context r d) (formalValue r d t d) (sharedValue r d t d))
      (right : Both (Environment.context r d) (formalValue r d u (d+1)) (sharedValue r d u (d+1)))
      (fresh : (Environment.context r d).occurs d = false)
      (next : (Environment.context r d).occurs (d+1) = false) :
      MatrixData r d (.lt t u)
  | negation {n d : Nat} {p : BForm n} (child : MatrixData r d p) :
      MatrixData r d (.neg p)
  | implication {n d : Nat} {p q : BForm n}
      (left : MatrixData r d p) (right : MatrixData r d q) :
      MatrixData r d (.imp p q)
  | conjunction {n d : Nat} {p q : BForm n}
      (left : MatrixData r d p) (right : MatrixData r d q) :
      MatrixData r d (.and p q)
  | universal {n d : Nat} {t : Term n} {p : BForm (n+1)}
      (w : Nat) (copy : Formula)
      (names : Quantifiers.CopyScope d (d+1) w (Environment.context r d)
        (Environment.natural d) (sharedMatrix r (d+1) p) (formalValue r d t (d+1)) copy)
      (term : Both (Environment.context r d)
        (formalValue r d t (d+1)) (sharedValue r d t (d+1)))
      (child : MatrixData r (d+1) p)
      (naturalForward : Tree (imp (Environment.natural d) (rawNatural d (d+2))))
      (naturalBackward : Tree (imp (rawNatural d (d+2)) (Environment.natural d)))
      (total : Tree (imp (Environment.context r d) (ex (d+1) (formalValue r d t (d+1)))))
      (unique : Tree (imp (Environment.context r d)
        (imp (conj (formalValue r d t (d+1)) copy) (eq w (d+1))))) :
      MatrixData r d (.all t p)
  | existential {n d : Nat} {t : Term n} {p : BForm (n+1)}
      (names : Quantifiers.Scope d (d+1) (Environment.natural d)
        (sharedMatrix r (d+1) p) (formalValue r d t (d+1)))
      (fresh : (Environment.context r d).occurs d = false)
      (next : (Environment.context r d).occurs (d+1) = false)
      (term : Both (Environment.context r d)
        (formalValue r d t (d+1)) (sharedValue r d t (d+1)))
      (child : MatrixData r (d+1) p)
      (naturalForward : Tree (imp (Environment.natural d) (rawNatural d (d+2))))
      (naturalBackward : Tree (imp (rawNatural d (d+2)) (Environment.natural d))) :
      MatrixData r d (.ex t p)

def compareMatrix {n r d : Nat} {p : BForm n} (data : MatrixData r d p) :
    Both (Environment.context r d) (sourceMatrix r d p) (sharedMatrix r d p) :=
  match data with
  | .equality left right fresh next =>
      Bounded.atom _ _ (eq _ _) left right fresh next
  | .membership left right fresh next =>
      Bounded.atom _ _ (mem _ _) left right fresh next
  | .negation child => Bounded.negation _ (compareMatrix child)
  | .implication left right => Bounded.implication (compareMatrix left) (compareMatrix right)
  | .conjunction left right => Bounded.conjunction (compareMatrix left) (compareMatrix right)
  | .universal _ _ names term child naturalForward naturalBackward total unique =>
      Bounded.universal names term (compareMatrix child) naturalForward naturalBackward total unique
  | .existential names fresh next term child naturalForward naturalBackward =>
      Bounded.existential names fresh next term (compareMatrix child) naturalForward naturalBackward
termination_by structural data

inductive BlockData (r : Nat) {n : Nat} (p : BForm n) : Nat → Nat → Type where
  | matrix {d : Nat} (data : MatrixData r d p) : BlockData r p d 0
  | next {d k : Nat}
      (child : BlockData r p (d+1) k)
      (fresh : (Environment.context r d).occurs d = false)
      (naturalForward : Tree (imp (Environment.natural d) (rawNatural d (d+1))))
      (naturalBackward : Tree (imp (rawNatural d (d+1)) (Environment.natural d))) :
      BlockData r p d (k+1)

def compareBlocks {n r d k : Nat} {p : BForm n} (data : BlockData r p d k) :
    Both (Environment.context r d) (sourceBlocks r d k p) (sharedBlocks r d k p) :=
  match data with
  | .matrix rows => compareMatrix rows
  | .next child fresh naturalForward naturalBackward =>
      Bounded.leading fresh (compareBlocks child) naturalForward naturalBackward
termination_by structural data

def compareBody (r : Nat) (data : BlockData r Laver.Arith.matrix 0 2) :
    Both (Environment.natural r) (sourceBody r) (fromB (body r)) :=
  compareBlocks data

#print axioms compareMatrix
#print axioms compareBlocks
#print axioms compareBody
end LTF.EXPORT.Shared
