import LTF.I.Rules

/-! A finite Horn presentation of B's wire format. The free-variable test
computes both polarities. The substitution relation constructs a result
only on the free-for domain. Newest proof lines are at the head. -/
namespace LTF.I.Checker
open Laver.Arith
open B.Internal Program

def diff (x y : T) := nodeT 3 [x,y]
def high (x y z : T) := nodeT 4 [x,y,z]
def span (p n : T) := nodeT 5 [p,n]
def yes (p x : T) := nodeT 6 [p,x]
def no (p x : T) := nodeT 7 [p,x]
def change (i x y j : T) := nodeT 8 [i,x,y,j]
def safe (p x y q : T) := nodeT 9 [p,x,y,q]
def bind (p n q : T) := nodeT 10 [p,n,q]
def ax (o p : T) := nodeT 11 [o,p]
def get (d i p : T) := nodeT 12 [d,i,p]
def scan (d : T) := nodeT 13 [d]
def check (d p : T) := nodeT 14 [d,p]
def form (p : T) := nodeT 15 [p]
def closed (p q : T) := nodeT 16 [p,q]

def comparisons : List Clause :=
  let a : T := .var 0
  let b : T := .var 1
  let c : T := .var 2
  [fact (diff a (.add a (next b))), fact (diff (.add a (next b)) a),
   fact (high a (.add a b) (.add a b)), fact (high (.add a b) a (.add a b)),
   fact (change a a b b), one (diff a b) (change a b c a)]

def atomic (op : T → T → T) : List Clause :=
  let i : T := .var 0
  let j : T := .var 1
  let x : T := .var 2
  let y : T := .var 3
  let u : T := .var 4
  let v : T := .var 5
  let a := op i j
  [one (high i j u) (span a (next u)),
   fact (yes a i), fact (yes a j), two (diff x i) (diff x j) (no a x),
   two (change i x y u) (change j x y v) (safe a x y (op u v))]

def syntaxRules : List Clause :=
  let a : T := .var 0
  let b : T := .var 1
  let x : T := .var 2
  let y : T := .var 3
  let i : T := .var 4
  let j : T := .var 5
  let u : T := .var 6
  let v : T := .var 7
  let c : T := .var 8
  [one (span a i) (form a),
   one (span a i) (span (negF a) i),
   three (span a i) (span b j) (high i j u) (span (impF a b) u),
   two (span a j) (high (next i) j u) (span (allF i a) u),
   one (yes a x) (yes (negF a) x), one (no a x) (no (negF a) x),
   one (yes a x) (yes (impF a b) x), one (yes b x) (yes (impF a b) x),
   two (no a x) (no b x) (no (impF a b) x),
   two (diff i x) (yes a x) (yes (allF i a) x),
   fact (no (allF i a) i), one (no a x) (no (allF i a) x),
   one (safe a x y u) (safe (negF a) x y (negF u)),
   two (safe a x y u) (safe b x y v) (safe (impF a b) x y (impF u v)),
   fact (safe (allF x a) x y (allF x a)),
   three (diff i x) (diff i y) (safe a x y u) (safe (allF i a) x y (allF i u)),
   three (diff i x) (no a x) (safe a x y u) (safe (allF i a) x y (allF i u)),
   fact (bind a (.num 0) a),
   two (bind a i c) (yes a i) (bind a (next i) (allF i c)),
   two (bind a i c) (no a i) (bind a (next i) c),
   two (span a i) (bind a i c) (closed a c)]

def logic : List Clause :=
  let a : T := .var 0
  let b : T := .var 1
  let c : T := .var 2
  let x : T := .var 3
  let y : T := .var 4
  [two (form a) (form b) (ax (nodeT 0 [a,b]) (impF a (impF b a))),
   three (form a) (form b) (form c) (ax (nodeT 1 [a,b,c])
     (impF (impF a (impF b c)) (impF (impF a b) (impF a c)))),
   two (form a) (form b) (ax (nodeT 2 [a,b])
     (impF (impF (negF b) (negF a)) (impF a b))),
   two (form a) (safe a x y b)
     (ax (nodeT 3 [x,y,a]) (impF (allF x a) b)),
   three (form a) (form b) (no a x)
     (ax (nodeT 4 [x,a,b]) (impF (allF x (impF a b)) (impF a (allF x b)))),
   fact (ax (nodeT 5 [x]) (eqF x x)),
   two (form a) (safe a x y b)
     (ax (nodeT 6 [x,y,a]) (impF (eqF x y) (impF a b)))]

def fixedZF (z : B.ZAx) := fact (ax (.num (B.Origin.zf z).code) (.num z.form.code))

def sep (p n : T) : T :=
  let A := Term.add n (.num 2)
  let B := next A
  allF A (exF B (allF (.num 0)
    (iffF (memF (.num 0) B) (andF (memF (.num 0) A) p))))

def repl (p n : T) : T :=
  let A := Term.add n (.num 2)
  let B := next A
  let t := Term.add n (.num 4)
  let x : T := .num 0
  let y : T := .num 1
  let unique := exF y (andF p (exF t (andF (eqF t y) (allF y (impF p (eqF y t))))))
  allF A (impF (allF x (impF (memF x A) unique))
    (exF B (allF y (iffF (memF y B) (exF x (andF (memF x A) p))))))

/-- The certificate for the extra scheme carries one number. It must
produce *both* numeral graphs before we can use the slot-zero one. -/
def schemes : List Clause :=
  let p : T := .var 0
  let n : T := .var 1
  let q : T := .var 2
  [two (span p n) (closed (sep p n) q) (ax (nodeT 7 [nodeT 7 [p]]) q),
   two (span p n) (closed (repl p n) q) (ax (nodeT 7 [nodeT 8 [p]]) q),
   one (ticket n p q) (ax (nodeT 8 [n]) (packT 0 p (.num B.embedding.body.code)))]

def line (p r : T) := nodeT 0 [p,r]

def tapes : List Clause :=
  let d : T := .var 0
  let a : T := .var 1
  let b : T := .var 2
  let i : T := .var 3
  let j : T := .var 4
  let r : T := .var 5
  let l : T := .var 6
  [fact (get (pairT (line a r) d) (.num 0) a),
   one (get d i a) (get (pairT l d) (next i) a),
   fact (scan (.num 0)),
   two (scan d) (ax r a) (scan (pairT (line a (nodeT 0 [r])) d)),
   three (scan d) (get d i (impF a b)) (get d j a)
     (scan (pairT (line b (nodeT 1 [i,j,a])) d)),
   two (scan d) (get d i a)
     (scan (pairT (line (allF j a) (nodeT 2 [i,j,a])) d)),
   two (scan d) (get d (.num 0) a) (check d a)]

def program : List Clause :=
  core ++ comparisons ++ atomic eqF ++ atomic memF ++ syntaxRules ++ logic ++
  [.ext, .empty, .pair, .union, .power, .infinity, .foundation].map fixedZF ++
  schemes ++ tapes

def prfTE : Form 2 := atom program 14 (.var 0) (.var 1)

theorem prfTE_spec (d q : Nat) :
    A.Outer.denotes prfTE d q ↔ Horn.Derivation program (B.node 14 [d,q]) :=
  atom_spec program 14 (.var 0) (.var 1) (push d (push q empty))

/-- Wire-level correspondence is independent of symbolic PA replay. -/
def WireCorrect : Prop :=
  ∀ d q, Horn.Derivation program (B.node 14 [d,q]) ↔ B.Prf_TE d q = true

theorem agrees (h : WireCorrect) (d q : Nat) :
    A.Outer.denotes prfTE d q ↔ B.Prf_TE d q = true :=
  (prfTE_spec d q).trans (h d q)

end LTF.I.Checker
