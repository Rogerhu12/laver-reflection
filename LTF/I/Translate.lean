import LTF.I.Rules

/-!
Ordinary branch of the translation. A uses pairs of fields with zero
padding, B uses lists of arguments. Names 0,1,2 are local to closed
templates, arithmetic variables and temporaries use names from 3 on.
The youngest variable at binding depth d has level d-1.
-/
namespace LTF.I.Translate
open Laver.Arith
open B.Internal Program

def src (tag : Nat) (x y : T) := pairT (.num tag) (pairT x y)
def value (t d j z p : T) := nodeT 3 [t,d,j,z,p]
def matrix (t d p : T) := nodeT 4 [t,d,p]
def block (k t d p : T) := nodeT 5 [k,t,d,p]
def name (i : T) := Term.add i (.num 3)

/-- Each placeholder is bound to the intended *high* variable before
invoking a template. Bound names inside a template are private to it. -/
def localize (i : Nat) (x p : T) := exF (.num i) (andF (eqF (.num i) x) p)
def natAt (x : T) :=
  localize 0 x (.num (B.ArithGraph.natural (m := 1) 0).body.code)
def succAt (x y : T) :=
  localize 0 x (localize 1 y (.num (B.succAt 0 1).code))

def binary (tag : Nat) (op : B.ArithGraph.Ternary) : Clause :=
  let a : T := .var 0
  let b : T := .var 1
  let d : T := .var 2
  let j : T := .var 3
  let z : T := .var 4
  let p : T := .var 5
  let q : T := .var 6
  let x := name j
  let y := name (next j)
  let r := localize 0 x (localize 1 y (localize 2 z (.num (op (j := 3) 0 1 2).body.code)))
  two (value a d (next (next j)) x p) (value b d (next (next j)) y q)
    (value (src tag a b) d j z (exF x (exF y (andF p (andF q r)))))

def terms : List Clause :=
  let i : T := .var 0
  let l : T := .var 1
  let j : T := .var 2
  let z : T := .var 3
  let a : T := .var 4
  let p : T := .var 5
  let d : T := .var 6
  let o : T := .num 0
  [fact (value (src 0 i o) (.add l (next i)) j z (eqF (name l) z)),
   fact (value (src 1 o o) d j z (localize 0 z (.num (B.nm 0 0).code))),
   one (value a d (next j) (name j) p)
     (value (src 2 a o) d j z (exF (name j) (andF p (succAt (name j) z)))),
   binary 3 B.ArithGraph.addition, binary 4 B.ArithGraph.multiplication,
   binary 5 B.ArithGraph.exponentiation]

def relation (tag : Nat) (rel : T → T → T) : Clause :=
  let a : T := .var 0
  let b : T := .var 1
  let d : T := .var 2
  let p : T := .var 3
  let q : T := .var 4
  let x := name d
  let y := name (next d)
  two (value a d (next (next d)) x p) (value b d (next (next d)) y q)
    (matrix (src tag a b) d (exF x (exF y (andF p (andF q (rel x y))))))

/-- Evaluate the bound outside the domain of the new variable. The
matrix under the binder can reuse the temporary y. -/
def bounded (univ : Bool) : Clause :=
  let a : T := .var 0
  let b : T := .var 1
  let d : T := .var 2
  let p : T := .var 3
  let q : T := .var 4
  let x := name d
  let y := name (next d)
  let guard := andF (natAt x) (memF x y)
  let body := if univ then allF x (impF guard q) else exF x (andF guard q)
  two (value a d (next (next d)) y p) (matrix b (next d) q)
    (matrix (src (if univ then 11 else 12) a b) d (exF y (andF p body)))

def formulas : List Clause :=
  let a : T := .var 0
  let b : T := .var 1
  let d : T := .var 2
  let p : T := .var 3
  let q : T := .var 4
  let k : T := .var 5
  let x := name d
  let o : T := .num 0
  [relation 6 eqF, relation 7 memF,
   two (matrix a d p) (matrix b d q) (matrix (src 8 a b) d (impF p q)),
   two (matrix a d p) (matrix b d q) (matrix (src 9 a b) d (andF p q)),
   fact (matrix (src 10 o o) d (negF (allF o (eqF o o)))),
   bounded true, bounded false,
   one (matrix a d p) (block o a d p),
   one (block k a (next d) p) (block (next k) a d (exF x (andF (natAt x) p))),
   one (block k a o p) (nodeT 6 [pairT k a,p])]

def program : List Clause := terms ++ formulas
def ordinary : Form 2 := atom program 6 (.var 0) (.var 1)

theorem ordinary_spec (r q : Nat) :
    A.Outer.denotes ordinary r q ↔ Horn.Derivation program (B.node 6 [r,q]) :=
  atom_spec program 6 (.var 0) (.var 1) (push r (push q empty))

end LTF.I.Translate
