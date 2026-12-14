import LTF.H6.Persistence

/-! Adapted from LA6/Defs. Values of the constructors in the successor clause of the ordinary
translation. The template is a numeral, the variables and the continuation
are arbitrary elements of the PA model. -/
namespace LTF.H6.Binders
open LTF.A.Model

variable {M : Type} [Ops M]

def un (i : Nat) (x : M) := pair (num i) (pair x (num 0))
def bin (i : Nat) (x y : M) := pair (num i) (pair x (pair y (num 0)))
def conj (x y : M) := un 2 (bin 3 x (un 2 y))
def existsAt (i x : M) := un 2 (bin 4 i (un 2 x))
def natGuard (x : M) :=
  existsAt (num 0) (conj (bin 0 (num 0) x)
    (num (B.ArithGraph.natural (m := 1) 0).body.code))
def wrapper (d u : M) := existsAt (add d (num 3)) (conj (natGuard (add d (num 3))) u)

def Prov (k c d p : M) :=
  sat (ext k (ext c (ext d (ext p (Fin.elim0 : Fin 0 → M)))))
    (B.Internal.Horn.prov I.Translate.program (B.Internal.nodeT 5 [.var 0,.var 1,.var 2,.var 3]))

end LTF.H6.Binders
