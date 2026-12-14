import LTF.EXPORT.SharedSyntax
import LTF.EXPORT.SharedEnvironment
import LTF.B.Translate

/-! A source-normalized term graph for the original arithmetic grammar.
The set names follow the independent writer's allocator. No semantic
identification of the two proof checkers occurs in this definition. -/
namespace LTF.EXPORT.Shared
open LTF.B (Fm)
open LTF.B.ZFHelpers (andF exF)
open Laver.Arith (Term)

def formalBinary (op : LTF.B.ArithGraph.Ternary) (z : Nat) (p q : Fm) : Fm :=
  exF (z+1) (exF (z+2) (andF p (andF q
    (op (j := z+3) ⟨z+1,by omega⟩ ⟨z+2,by omega⟩ ⟨z,by omega⟩).body)))

/-- Old arithmetic variables retain their set name under a new binder. -/
def formalTerm {n : Nat} (r d : Nat) : Term n → Nat → Fm
  | .var i,z => .eq (if i.val < d then d-1-i.val else r) z
  | .num k,z => LTF.B.nm k z
  | .add t u,z => formalBinary LTF.B.ArithGraph.addition z
      (formalTerm r d t (z+1)) (formalTerm r d u (z+2))
  | .mul t u,z => formalBinary LTF.B.ArithGraph.multiplication z
      (formalTerm r d t (z+1)) (formalTerm r d u (z+2))
  | .pow t u,z => formalBinary LTF.B.ArithGraph.exponentiation z
      (formalTerm r d t (z+1)) (formalTerm r d u (z+2))

def formalValue {n : Nat} (r d : Nat) (t : Term n) (z : Nat) :
    LTF.C.Hilbert.Formula := LTF.C.Hilbert.Formula.fromB (formalTerm r d t z)

def sharedValue {n : Nat} (r d : Nat) (t : Term n) (z : Nat) :
    LTF.C.Hilbert.Formula := LTF.C.Hilbert.Formula.fromB (term r d (LTF.A.encodeTerm t) z)

#check formalTerm
#check formalValue
#check sharedValue
end LTF.EXPORT.Shared
