import LTF.B.FromTape.GraphTemplate
import LTF.A.TruthEquation
import LTF.EXPORT.LogicalLiterals
import LTF.EXPORT.TranslationTrace

/-! A finite syntactic template for the original period block. The one
free arithmetic argument is represented by a named set variable r.
Every constructor follows the independent translation's value rows. -/
namespace LTF.EXPORT.Shared
open LTF.A (Tm Bd Block)
open LTF.B (Fm)
open LTF.B.ZFHelpers (andF exF)

def nextValue (z : Nat) (p : Fm) : Fm :=
  exF (z+1) (andF p (LTF.B.FromTape.GraphTemplate.succZ (z+1) z (z+2)))

def binaryValue (op : Nat → Nat → Nat → LTF.B.FromTape.GraphTemplate.Z) (z : Nat) (p q : Fm) : Fm :=
  exF (z+1) (exF (z+2) (andF p (andF q (op (z+1) (z+2) z (z+3)))))

def atom (rel : Nat → Nat → Fm) (d : Nat) (p q : Fm) : Fm :=
  exF d (exF (d+1) (andF p (andF q (rel d (d+1)))))

def restrict (d : Nat) : Fm := andF (LTF.B.FromTape.GraphTemplate.natZ d (d+2)) (.mem d (d+1))

def univ (d : Nat) (p q : Fm) : Fm :=
  exF (d+1) (andF p (.all d (.imp (restrict d) q)))

def exist (d : Nat) (p q : Fm) : Fm :=
  exF (d+1) (andF p (exF d (andF (restrict d) q)))

def binder (d : Nat) (p : Fm) : Fm :=
  exF d (andF (LTF.B.FromTape.GraphTemplate.natZ d (d+1)) p)

/-- The first d variables are bound arithmetic variables. The sole
remaining parameter is read as the free set name r. -/
def term {n : Nat} (r d : Nat) : Tm n → Nat → Fm
  | .var i,z => .eq z (if i.val < d then d-1-i.val else r)
  | .zero,z => LTF.B.FromTape.GraphTemplate.emptyZ z (z+1)
  | .succ t,z => nextValue z (term r d t (z+1))
  | .add t u,z => binaryValue LTF.B.FromTape.GraphTemplate.addZ z (term r d t (z+1)) (term r d u (z+2))
  | .mul t u,z => binaryValue LTF.B.FromTape.GraphTemplate.mulZ z (term r d t (z+1)) (term r d u (z+2))
  | .pow t u,z => binaryValue LTF.B.FromTape.GraphTemplate.powZ z (term r d t (z+1)) (term r d u (z+2))

def matrix {n : Nat} (r d : Nat) : Bd n → Fm
  | .bot => .neg (.all d (.eq d d))
  | .eq t u => atom Fm.eq d (term r d t d) (term r d u (d+1))
  | .lt t u => atom Fm.mem d (term r d t d) (term r d u (d+1))
  | .imp p q => .imp (matrix r d p) (matrix r d q)
  | .conj p q => andF (matrix r d p) (matrix r d q)
  | .all t p => univ d (term r d t (d+1)) (matrix r (d+1) p)
  | .ex t p => exist d (term r d t (d+1)) (matrix r (d+1) p)

def prefix {n : Nat} (r d : Nat) : Nat → Bd n → Fm
  | 0,p => matrix r d p
  | k+1,p => binder d (prefix r (d+1) k p)

def body (r : Nat) : Fm :=
  prefix r 0 LTF.A.sigmaBlock.arity LTF.A.sigmaBlock.body

def parameter : Nat := 4096

open LTF.A.Model
open LTF.B.FromTape
variable {M : Type} [Ops M]

/-- Model evaluation keeps the syntax tree fixed. The numeric row and
its numeral parameter will be substituted separately inside PA. -/
def termCode {n : Nat} (r : M) (d : Nat) : Tm n → M → M
  | .var i,z => Source.equal z (if i.val < d then num (d-1-i.val) else r)
  | .zero,z => Translate.emptyAt z
  | .succ t,z => Translate.Graph.nextValue z (termCode r d t (S z))
  | .add t u,z => Translate.Graph.binaryValue Translate.Graph.addZ z
      (termCode r d t (S z)) (termCode r d u (S (S z)))
  | .mul t u,z => Translate.Graph.binaryValue Translate.Graph.mulZ z
      (termCode r d t (S z)) (termCode r d u (S (S z)))
  | .pow t u,z => Translate.Graph.binaryValue Translate.Graph.powZ z
      (termCode r d t (S z)) (termCode r d u (S (S z)))

def matrixCode {n : Nat} (r : M) (d : Nat) : Bd n → M
  | .bot => Source.negS (Source.allS (num d) (Source.equal (num d) (num d)))
  | .eq t u => Translate.atom (num d) (termCode r d t (num d))
      (termCode r d u (S (num d))) Source.equal
  | .lt t u => Translate.atom (num d) (termCode r d t (num d))
      (termCode r d u (S (num d))) Source.member
  | .imp p q => Source.impS (matrixCode r d p) (matrixCode r d q)
  | .conj p q => Source.andS (matrixCode r d p) (matrixCode r d q)
  | .all t p => Translate.Graph.univ (num d) (termCode r d t (S (num d)))
      (matrixCode r (d+1) p)
  | .ex t p => Translate.Graph.exist (num d) (termCode r d t (S (num d)))
      (matrixCode r (d+1) p)

def prefixCode {n : Nat} (r : M) (d : Nat) : Nat → Bd n → M
  | 0,p => matrixCode r d p
  | k+1,p => Translate.Graph.binder (num d) (prefixCode r (d+1) k p)

def bodyCode (r : M) : M :=
  prefixCode r 0 LTF.A.sigmaBlock.arity LTF.A.sigmaBlock.body

end LTF.EXPORT.Shared
