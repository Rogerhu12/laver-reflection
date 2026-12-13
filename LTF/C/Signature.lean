import LTF.C.Hilbert

/-! Fixed variable conventions for the generator and induction. -/
namespace LTF.C.Statement
open Hilbert Hilbert.Formula

def successor (x y : Nat) :=
  all 7 (Formula.iff (mem 7 y) (imp (neg (mem 7 x)) (eq 7 x)))

def body (N E S : Formula) :=
  all 0 (imp N (all 1 (imp (successor 0 1)
    (all 2 (imp (successor 1 2) (imp (E.change 0 2) S))))))

def inductiveAtZero :=
  let base := all 4 (imp (all 7 (neg (mem 7 4))) (mem 4 3))
  let step := all 4 (imp (mem 4 3) (all 5 (imp (successor 4 5) (mem 5 3))))
  all 3 (imp base (imp step (mem 0 3)))

def denial (E : Formula) :=
  all 1 (imp (successor 0 1) (all 0 (imp (successor 1 0) (neg E))))

def contract (E S : Formula) := all 0 (imp inductiveAtZero (imp (neg (denial E)) S))

end LTF.C.Statement
