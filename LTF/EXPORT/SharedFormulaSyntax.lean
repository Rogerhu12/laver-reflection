import LTF.EXPORT.SharedTermSyntax
import LTF.EXPORT.SharedQuantifiers

/-! The old bounded arithmetic syntax after the variable graph in
each bound test has been eliminated. Quantifier movement remains a
proved operation, not a definitional identification. -/
namespace LTF.EXPORT.Shared
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (BForm)

def rawNatural (d i : Nat) : Formula :=
  fromB (LTF.B.FromTape.GraphTemplate.natZ d i)

def sourceMatrix {n : Nat} (r d : Nat) : BForm n → Formula
  | .eq t u => ex d (ex (d+1)
      (conj (formalValue r d t d) (conj (formalValue r d u (d+1)) (eq d (d+1)))))
  | .lt t u => ex d (ex (d+1)
      (conj (formalValue r d t d) (conj (formalValue r d u (d+1)) (mem d (d+1)))))
  | .neg p => neg (sourceMatrix r d p)
  | .imp p q => imp (sourceMatrix r d p) (sourceMatrix r d q)
  | .and p q => conj (sourceMatrix r d p) (sourceMatrix r d q)
  | .all t p => Quantifiers.beforeAll d (d+1) (Environment.natural d)
      (sourceMatrix r (d+1) p) (formalValue r d t (d+1))
  | .ex t p => Quantifiers.beforeEx d (d+1) (Environment.natural d)
      (sourceMatrix r (d+1) p) (formalValue r d t (d+1))

def sharedMatrix {n : Nat} (r d : Nat) (p : BForm n) : Formula :=
  fromB (matrix r d (LTF.A.encodeBd p))

def sourceBlocks {n : Nat} (r d : Nat) : Nat → BForm n → Formula
  | 0,p => sourceMatrix r d p
  | k+1,p => ex d (conj (Environment.natural d) (sourceBlocks r (d+1) k p))

def sharedBlocks {n : Nat} (r d k : Nat) (p : BForm n) : Formula :=
  fromB (blocks r d k (LTF.A.encodeBd p))

def sourceBody (r : Nat) : Formula := sourceBlocks r 0 2 Laver.Arith.matrix

theorem sharedBody (r : Nat) : sharedBlocks r 0 2 Laver.Arith.matrix = fromB (body r) := rfl

end LTF.EXPORT.Shared
