import LTF.SUPPLY.OutputCases
import LTF.H6.BlockSyntax

/-!
# Introduction rules of the ordinary program in arbitrary PA models

Apply each actual clause to a ten-slot assignment. Both premises and
the output are the internal rows used by the program, with no external
derivation or standardness restriction on a code.
-/
namespace LTF.TOP3.Signs.Rows
open LTF.A.Model
open LTF.I.Translate LTF.I.Translate.PAInd LTF.I.Translate.Internal
variable {M : Type} [Ops M] [IsPA M] {x y p q j k d : M}

private def fields (a b c d e f g : M) (i : Fin 10) : M :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

private theorem base : Derived program (num 0 : M) :=
  (satDerived (M := M) Fin.elim0 program (.num 0)).mp
    (sound (B.Internal.Horn.zero program) Fin.elim0)

private theorem run (i : Nat) (hi : i < program.length)
    (γ : Fin program[i].arity → M)
    (l : Derived program (val γ program[i].lhs))
    (r : Derived program (val γ program[i].rhs)) :
    Derived program (val γ program[i].head) :=
  derivedStep _ (List.getElem_mem hi) γ l r

theorem variableRow (l i j z : M) :
    Derived program (termRow (node 0 i (num 0)) (add l (S i)) j z (bin 0 (high l) z)) :=
  run 0 (by decide) (fields i l j z i i i) base base

theorem zeroRow (d j z : M) :
    Derived program (termRow (node 1 (num 0) (num 0)) d j z (emptyAt z)) :=
  run 1 (by decide) (fields d d j z d d d) base base

theorem succRow (z : M) (h : Derived program (termRow x d (S j) (high j) p)) :
    Derived program (termRow (node 2 x (num 0)) d j z (Internal.succAt j z p)) :=
  run 2 (by decide) (fields d d j z x p d) h base

theorem addRow (z : M)
    (l : Derived program (termRow x d (S (S j)) (high j) p))
    (r : Derived program (termRow y d (S (S j)) (high (S j)) q)) :
    Derived program (termRow (node 3 x y) d j z (opAt B.ArithGraph.addition j z p q)) :=
  run 3 (by decide) (fields x y d j z p q) l r

theorem mulRow (z : M)
    (l : Derived program (termRow x d (S (S j)) (high j) p))
    (r : Derived program (termRow y d (S (S j)) (high (S j)) q)) :
    Derived program (termRow (node 4 x y) d j z (opAt B.ArithGraph.multiplication j z p q)) :=
  run 4 (by decide) (fields x y d j z p q) l r

theorem powRow (z : M)
    (l : Derived program (termRow x d (S (S j)) (high j) p))
    (r : Derived program (termRow y d (S (S j)) (high (S j)) q)) :
    Derived program (termRow (node 5 x y) d j z (opAt B.ArithGraph.exponentiation j z p q)) :=
  run 5 (by decide) (fields x y d j z p q) l r

theorem eqRow
    (l : Derived program (termRow x d (S (S d)) (high d) p))
    (r : Derived program (termRow y d (S (S d)) (high (S d)) q)) :
    Derived program (matrixRow (node 6 x y) d (relationAt 0 d p q)) :=
  run 6 (by decide) (fields x y d p q d d) l r

theorem memRow
    (l : Derived program (termRow x d (S (S d)) (high d) p))
    (r : Derived program (termRow y d (S (S d)) (high (S d)) q)) :
    Derived program (matrixRow (node 7 x y) d (relationAt 1 d p q)) :=
  run 7 (by decide) (fields x y d p q d d) l r

theorem impRow (l : Derived program (matrixRow x d p)) (r : Derived program (matrixRow y d q)) :
    Derived program (matrixRow (node 8 x y) d (bin 3 p q)) :=
  run 8 (by decide) (fields x y d p q d d) l r

theorem bothRow (l : Derived program (matrixRow x d p)) (r : Derived program (matrixRow y d q)) :
    Derived program (matrixRow (node 9 x y) d (conj p q)) :=
  run 9 (by decide) (fields x y d p q d d) l r

theorem botRow (d : M) :
    Derived program (matrixRow (node 10 (num 0) (num 0)) d (botCode M)) :=
  run 10 (by decide) (fields d d d d d d d) base base

theorem allRow
    (l : Derived program (termRow x d (S (S d)) (high (S d)) p))
    (r : Derived program (matrixRow y (S d) q)) :
    Derived program (matrixRow (node 11 x y) d (allAt d p q)) :=
  run 11 (by decide) (fields x y d p q d d) l r

theorem exRow
    (l : Derived program (termRow x d (S (S d)) (high (S d)) p))
    (r : Derived program (matrixRow y (S d) q)) :
    Derived program (matrixRow (node 12 x y) d (exAt d p q)) :=
  run 12 (by decide) (fields x y d p q d d) l r

theorem endRow (h : Derived program (matrixRow x d p)) :
    Derived program (blockRow (num 0) x d p) :=
  run 13 (by decide) (fields x x d p x x x) h base

theorem wrapRow (h : Derived program (blockRow k x (S d) p)) :
    Derived program (blockRow (S k) x d (wrap d p)) :=
  run 14 (by decide) (fields x x d p x k x) h base

theorem prov (h : Derived program (blockRow k x d p)) : H6.Binders.Prov k x d p :=
  (satDerived (ext k (ext x (ext d (ext p Fin.elim0)))) program
    (B.Internal.nodeT 5 [.var 0,.var 1,.var 2,.var 3])).mpr h

#print axioms addRow
#print axioms powRow
#print axioms allRow
#print axioms wrapRow
#print axioms prov
end LTF.TOP3.Signs.Rows
