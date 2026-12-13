import LTF.F.Paths

/-! Object formulas for checking local signs. No predicate for
satisfaction of the whole matrix occurs in the checker. -/
namespace LTF.F.Internal.Cells
open Laver.Arith
open Laver.Arith.Term (num var)
variable {n : Nat}

/-- Formula parameters for one bit read and one term evaluation.
Arguments are (mask,code,assignment) and (cutoff,code,assignment,value). -/
structure Graphs where
  bit : Form 3
  term : Form 4

def either (p q : Form n) : Form n := .imp (.neg p) q

def node (i : Nat) (x y : Term n) : Term n :=
  Triple.Component.cons (num i) (Triple.Component.cons x y)

def four (b c a v : Term n) : Sub 4 n :=
  Fin.cases (motive := fun _ => Term n) b (Paths.args c a v)

variable (G : Graphs)
def bit (s c a : Term n) := Paths.get G.bit s c a
def term (b c a v : Term n) := G.term.sub (four b c a v)

/-- Base slots B,p,q,c,a. After binding x,y the slots are
y,x,B,p,q,c,a. The term results w,v precede these. -/
def bottom : Form 5 :=
  .and (.eq (var 3) (node 10 (num 0) (num 0))) (.neg (bit G (var 2) (var 3) (var 4)))

def atomic (tag : Nat) (cmp : Form 9) : Form 5 :=
  .ex (.ex (.and (.eq (var 5) (node tag (var 1) (var 0)))
    (.ex (.ex (.and (term G (var 4) (var 3) (var 8) (var 1))
      (.and (term G (var 4) (var 2) (var 8) (var 0))
        (.iff (bit G (var 6) (var 7) (var 8)) cmp)))))))

def binary (tag : Nat) (op : Form 7 → Form 7 → Form 7) : Form 5 :=
  .ex (.ex (.and (.eq (var 5) (node tag (var 1) (var 0)))
    (.and (bit G (var 3) (var 1) (var 6))
      (.and (bit G (var 3) (var 0) (var 6))
        (.iff (bit G (var 4) (var 5) (var 6))
          (op (bit G (var 4) (var 1) (var 6)) (bit G (var 4) (var 0) (var 6))))))))

/-- Inside the last binder the slots are i,v,y,x,B,p,q,c,a. -/
def childEnv : Term 9 := Triple.Component.cons (var 0) (var 8)
def child : Form 9 := bit G (var 6) (var 2) childEnv

def ready : Form 8 :=
  .all (.imp (.lt (var 0) (Laver.Arith.next (var 1)))
    (.and (.lt childEnv (var 4)) (bit G (var 5) (var 2) childEnv)))

def quantify (tag : Nat) (result : Form 8) : Form 5 :=
  .ex (.ex (.and (.eq (var 5) (node tag (var 1) (var 0)))
    (.ex (.and (term G (var 3) (var 2) (var 7) (var 0))
      (.and (ready G) (.iff (bit G (var 5) (var 6) (var 7)) result))))))

def inspect : Form 5 :=
  either (bottom G)
    (either (atomic G 6 (.eq (var 1) (var 0)))
    (either (atomic G 7 (.lt (var 1) (var 0)))
    (either (binary G 8 Form.imp)
    (either (binary G 9 Form.and)
    (either (quantify G 11 (.all (.imp (.lt (var 0) (var 1)) (child G))))
      (quantify G 12 (.ex (.and (.lt (var 0) (var 1)) (child G)))))))))

/-- a,c,B,p,q are permuted to B,p,q,c,a. -/
def reorder : Sub 5 5 :=
  Fin.cases (motive := fun _ => Term 5) (var 2) (four (var 3) (var 4) (var 1) (var 0))

def table : Form 3 :=
  .all (.all (.imp (.lt (var 1) (var 2))
    (.imp (.lt (var 0) (var 2))
      (.imp (bit G (var 3) (var 1) (var 0)) ((inspect G).sub reorder)))))

/-- Open the header and the two masks. The slots of the inner body
are m,t,q,p,B,z,r,i,d,a,b. -/
def evidence : Form 6 :=
  .ex (.ex (.ex (.ex (.ex
    (.and (.eq (var 10) (Triple.Component.cons (var 1) (var 0)))
    (.and (.lt (var 0) (var 4))
    (.and (.lt (var 5) (var 4))
    (.and (bit G (var 3) (var 0) (var 5))
    (.and (bit G (var 2) (var 0) (var 5))
      (Paths.get (table G) (var 4) (var 3) (var 2)))))))))))

#check inspect
#check evidence
#print axioms evidence
end LTF.F.Internal.Cells
