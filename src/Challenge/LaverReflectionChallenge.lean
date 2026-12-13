module

public import Init

/-!
# Laver tables and uniform reflection

Independent statement. The sole open theorem is at the end. Everything in its
type is syntax, including the computations with variable input codes.
-/

@[expose] public section

namespace Laver.Arith
noncomputable section

/-! ## First-order PA with exponentiation and full induction -/

inductive Term (n : Nat) where
  | var (i : Fin n)
  | num (k : Nat)
  | add (a b : Term n)
  | mul (a b : Term n)
  | pow (a b : Term n)

inductive Form : Nat → Type where
  | eq {n} (a b : Term n) : Form n
  | lt {n} (a b : Term n) : Form n
  | neg {n} (p : Form n) : Form n
  | imp {n} (p q : Form n) : Form n
  | all {n} (p : Form (n+1)) : Form n

variable {n m : Nat}

abbrev Sub (n m : Nat) := Fin n → Term m
/- Give the term printer a public case split. In the shared files lifting
reuses this split, while substitution is compiled in a separate module. -/
def instReprTerm.repr : Term n → Std.Format
  | .var i => "v" ++ _root_.repr i.val
  | .num j => _root_.repr j
  | .add x y => Std.Format.paren (instReprTerm.repr x ++ " + " ++ instReprTerm.repr y)
  | .mul x y => Std.Format.paren (instReprTerm.repr x ++ " * " ++ instReprTerm.repr y)
  | .pow x y => Std.Format.paren (instReprTerm.repr x ++ " ^ " ++ instReprTerm.repr y)

def Term.lift : Term n → Term (n+1)
  | .var i => .var i.succ
  | .num k => .num k
  | .add x y => .add x.lift y.lift
  | .mul x y => .mul x.lift y.lift
  | .pow x y => .pow x.lift y.lift
set_option bootstrap.genMatcherCode false in
def Term.sub (s : Sub n m) : Term n → Term m
  | .var i => s i
  | .num k => .num k
  | .add x y => .add (x.sub s) (y.sub s)
  | .mul x y => .mul (x.sub s) (y.sub s)
  | .pow x y => .pow (x.sub s) (y.sub s)
def Sub.plug (t : Term n) : Sub (n+1) n := Fin.cases t Term.var
def Sub.shift (n : Nat) : Sub n (n+1) := fun i => .var i.succ
def Sub.up (s : Sub n m) : Sub (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => (s i).lift)
def Form.sub {n m : Nat} (s : Sub n m) : Form n → Form m
  | .eq x y => .eq (x.sub s) (y.sub s)
  | .lt x y => .lt (x.sub s) (y.sub s)
  | .neg p => .neg (p.sub s)
  | .imp p q => .imp (p.sub s) (q.sub s)
  | .all p => .all (p.sub s.up)

def Form.inst (p : Form (n+1)) (t : Term n) := p.sub (Sub.plug t)
def Form.lift (p : Form n) := p.sub (Sub.shift n)
def Form.and (p q : Form n) : Form n := .neg (.imp p (.neg q))
def Form.iff (p q : Form n) : Form n := (p.imp q).and (q.imp p)
def Form.ex (p : Form (n+1)) : Form n := .neg (.all (.neg p))
def next (t : Term n) := t.add (.num 1)
-- Keep the two nonzero witnesses for indexed variables distinct across
-- the substitution and induction interfaces, as in the shared calculus.
theorem succSub._proof_1 (n : Nat) : NeZero (n+1) :=
  @instNeZeroNatHAdd_1 n 1 (@Nat.instNeZeroSucc 0)
def succSub (n : Nat) : Sub (n+1) (n+1) :=
  Fin.cases (next (.var (@OfNat.ofNat (Fin (n+1)) (nat_lit 0)
    (@Fin.instOfNat (n+1) (succSub._proof_1 n) (nat_lit 0))))) (fun i => .var i.succ)

inductive Peano : {n : Nat} → Form n → Prop where
  | numeral {n : Nat} (j : Nat) : Peano (n := n) (.eq (.num (j+1)) (next (.num j)))
  | nz {n : Nat} (x : Term n) : Peano (.neg (.eq (next x) (.num 0)))
  | inj {n : Nat} (x y : Term n) : Peano (.imp (.eq (next x) (next y)) (.eq x y))
  | add0 {n : Nat} (x : Term n) : Peano (.eq (.add x (.num 0)) x)
  | addS {n : Nat} (x y : Term n) : Peano (.eq (.add x (next y)) (next (.add x y)))
  | mul0 {n : Nat} (x : Term n) : Peano (.eq (.mul x (.num 0)) (.num 0))
  | mulS {n : Nat} (x y : Term n) : Peano (.eq (.mul x (next y)) (.add (.mul x y) x))
  | pow0 {n : Nat} (x : Term n) : Peano (.eq (.pow x (.num 0)) (.num 1))
  | powS {n : Nat} (x y : Term n) : Peano (.eq (.pow x (next y)) (.mul (.pow x y) x))
  | ldef {n : Nat} (x y : Term n) : Peano (.iff (.lt x y)
      (.ex (.eq y.lift (.add x.lift (next (.var 0))))))
  | induction {n : Nat} (p : Form (n+1)) : Peano
      (.imp (p.inst (.num 0)) (.imp (.all (.imp p (p.sub (succSub n)))) (.all p)))

abbrev Context (n : Nat) := List (Form n)
def raiseCtx (Γ : Context n) : Context (n+1) := Γ.map Form.lift

inductive Proof : {n : Nat} → Context n → Form n → Prop where
  | hyp {n : Nat} {Γ : Context n} {p} : p ∈ Γ → Proof Γ p
  | base {n : Nat} {Γ : Context n} {p} : Peano p → Proof Γ p
  | weak {n : Nat} {Γ Δ : Context n} {p} : Proof Γ p → (∀ x, x ∈ Γ → x ∈ Δ) → Proof Δ p
  | intro {n : Nat} {Γ : Context n} {p q} : Proof (p :: Γ) q → Proof Γ (.imp p q)
  | mp {n : Nat} {Γ : Context n} {p q} : Proof Γ (.imp p q) → Proof Γ p → Proof Γ q
  | pair {n : Nat} {Γ : Context n} {p q} : Proof Γ p → Proof Γ q → Proof Γ (.and p q)
  | fst {n : Nat} {Γ : Context n} {p q} : Proof Γ (.and p q) → Proof Γ p
  | snd {n : Nat} {Γ : Context n} {p q} : Proof Γ (.and p q) → Proof Γ q
  | reductio {n : Nat} {Γ : Context n} {p q} :
      Proof (.neg p :: Γ) q → Proof (.neg p :: Γ) (.neg q) → Proof Γ p
  | negI {n : Nat} {Γ : Context n} {p q} :
      Proof (p :: Γ) q → Proof (p :: Γ) (.neg q) → Proof Γ (.neg p)
  | gen {n : Nat} {Γ : Context n} {p} : Proof (raiseCtx Γ) p → Proof Γ (.all p)
  | spec {n : Nat} {Γ : Context n} {p} : Proof Γ (.all p) → (t : Term n) → Proof Γ (p.inst t)
  | fresh {n : Nat} {Γ : Context n} {p} : Proof Γ (.all p) → Proof (raiseCtx Γ) p
  | exI {n : Nat} {Γ : Context n} {p : Form (n+1)} (t : Term n) : Proof Γ (p.inst t) → Proof Γ (.ex p)
  | exE {n : Nat} {Γ : Context n} {p q} :
      Proof Γ (.ex p) → Proof (p :: raiseCtx Γ) (Form.lift q) → Proof Γ q
  | refl {n : Nat} {Γ : Context n} (t : Term n) : Proof Γ (.eq t t)
  | replace {n : Nat} {Γ : Context n} (p : Form (n+1)) {t u} :
      Proof Γ (.eq t u) → Proof Γ (p.inst t) → Proof Γ (p.inst u)

abbrev PA (p : Form 0) : Prop := Proof [] p

end
end Laver.Arith

namespace LaverReflection
open Laver.Arith

/-! ## Building closed arithmetic sentences

A binder introduced at depth i is slot n-1-i at depth n. The dummy case
outside its scope is unreachable in the builders below. -/

abbrev T := (n : Nat) → Term n
abbrev F := (n : Nat) → Form n
def slot (i : Nat) : T := fun n =>
  if h : i < n then
    .var ⟨n-1-i, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (Nat.zero_lt_of_lt h) (Nat.zero_lt_succ 0))⟩
  else .num 0
def N (k : Nat) : T := fun _ => .num k
def plus (x y : T) : T := fun n => .add (x n) (y n)
def times (x y : T) : T := fun n => .mul (x n) (y n)
def power (x y : T) : T := fun n => .pow (x n) (y n)
def inc (x : T) := plus x (N 1)
def eqn (x y : T) : F := fun n => .eq (x n) (y n)
def less (x y : T) : F := fun n => .lt (x n) (y n)
def no (p : F) : F := fun n => .neg (p n)
def both (p q : F) : F := fun n => .and (p n) (q n)
def arr (p q : F) : F := fun n => .imp (p n) (q n)
def eitherF (p q : F) := arr (no p) q
def iffF (p q : F) : F := fun n => .iff (p n) (q n)
def each (p : T → F) : F := fun n => .all (p (slot n) (n+1))
def someF (p : T → F) : F := fun n => .ex (p (slot n) (n+1))
def two (p : T → T → F) := someF fun x => someF (p x)
def three (p : T → T → T → F) := someF fun x => two (p x)
def four (p : T → T → T → T → F) := someF fun x => three (p x)

local infixr:65 " +ₐ " => plus
local infixr:70 " *ₐ " => times
local infixr:75 " ^ₐ " => power
local infix:50 " ≐ " => eqn
local infix:50 " ≺ₐ " => less
local infixr:40 " ⋏ " => both
local infixr:35 " ⋎ " => eitherF
local infixr:30 " ⟹ " => arr
local infix:25 " ⟺ " => iffF

def everyLt (t : T) (p : T → F) := each fun x => x ≺ₐ t ⟹ p x
def someLt (t : T) (p : T → F) := someF fun x => x ≺ₐ t ⋏ p x
def digit (B c i v : T) : F :=
  let w := B ^ₐ i
  v ≺ₐ B ⋏ someLt (inc c) fun q => someLt w fun r => c ≐ r +ₐ w *ₐ (v +ₐ B *ₐ q)

/-! ## Finite tables

Use residues with 0 representing the last element. First column is
cyclic successor. Each entry is a unique digit with value below d. -/

def cell (d c a b : T) := digit (inc d) c (b +ₐ d *ₐ a)
def valid (d c : T) : F :=
  let C := cell d c
  let allD := everyLt d
  let exD := someLt d
  (allD fun a => allD fun b => exD (C a b)) ⋏
  (allD fun a => (inc a ≺ₐ d ⟹ C a (N 1) (inc a)) ⋏
                 (inc a ≐ d ⟹ C a (N 1) (N 0))) ⋏
  (allD fun a => allD fun b => allD fun z =>
    exD fun u => exD fun v => exD fun w => exD fun r =>
      C b z u ⋏ C a b v ⋏ C a z w ⋏ C a u r ⋏ C v w r)

/-- A positive shift first returns row 1 to residue 0 at its least period.
Use the first-return certificate, including the independent size check. -/
def LT : Form 0 :=
  (each fun k => someF fun n => someF fun c =>
    let d := N 2 ^ₐ n
    let h := N 2 ^ₐ k
    N 0 ≺ₐ n ⋏ c ≺ₐ inc d ^ₐ (d *ₐ d) ⋏ valid d c ⋏ no (d ≺ₐ h) ⋏
    everyLt h fun j => N 0 ≺ₐ j ⟹ no (cell d c (N 1) j (N 0))) 0

/-! ## Arithmetized finite computations

A row is a tagged tuple. A tape records base, positive length and a digit
string. Every premise must occur strictly earlier. The goal is the last row.
The step builders expand to first-order formulas, with no predicate variables.
-/

def cons (x y : T) := (N 2 ^ₐ x) *ₐ inc (N 2 *ₐ y)
def tag (k : Nat) (xs : List T) := cons (N k) (xs.foldr cons (N 0))
abbrev Prior := Nat → List T → F
abbrev Rule := Prior → T → F

def tape (rule : Rule) (d goal : T) : F :=
  three fun B l c =>
    let read := digit B c
    let seen := fun i k xs => someLt i fun j => read j (tag k xs)
    d ≐ cons B (cons l c) ⋏ N 1 ≺ₐ B ⋏ c ≺ₐ B ^ₐ l ⋏
    (someLt l fun i => inc i ≐ l ⋏ read i goal) ⋏
    (everyLt l fun i => someLt B fun row => read i row ⋏ rule (seen i) row)

def trace (rule : Rule) (k : Nat) (xs : List T) :=
  someF fun d => tape rule d (tag k xs)
def row₂ (r : T) (k : Nat) (p : T → T → F) :=
  two fun a b => r ≐ tag k [a,b] ⋏ p a b
def row₃ (r : T) (k : Nat) (p : T → T → T → F) :=
  three fun a b c => r ≐ tag k [a,b,c] ⋏ p a b c
def row₄ (r : T) (k : Nat) (p : T → T → T → T → F) :=
  four fun a b c d => r ≐ tag k [a,b,c,d] ⋏ p a b c d

/-- Row 0 drops exactly i heads from list a, leaving suffix s. -/
def dropRule : Rule := fun H r => row₃ r 0 fun a i s =>
  (i ≐ N 0 ⋏ a ≐ s) ⋎ (three fun x b j => a ≐ cons x b ⋏ i ≐ inc j ⋏ H 0 [b,j,s])
def lookup (H : Prior) (a i v : T) := someF fun s => H 0 [a,i,cons v s]

/-! ## Existential arithmetic

A block is cons k p. The matrix p has k witness slots before the parameters.
Arithmetic trees have two fields, unused fields zero. Tags 0–5 are variable,
zero, successor, addition, multiplication and power. Tags 6–12 are equality,
order, implication, conjunction, false, bounded universal and bounded existential.
-/

def node (k : Nat) (x y : T) := cons (N k) (cons x y)
def zeroCode := node 1 (N 0) (N 0)
def succCode (t : T) := node 2 t (N 0)
def anyOf (ks : List Nat) (p : Nat → F) : F :=
  (ks.map p).foldr eitherF (no (N 0 ≐ N 0))

/-- Rows 1, 2 and 3 build numerals and substitute in terms and matrices.
a is the parameter list, h counts all locally bound slots. Both children of a
binder are checked, even when the bound evaluates to zero. -/
def substRule : Rule := fun H r =>
  dropRule H r ⋎
  (row₂ r 1 fun v t => (v ≐ N 0 ⋏ t ≐ zeroCode) ⋎
    (two fun w u => v ≐ inc w ⋏ t ≐ succCode u ⋏ H 1 [w,u])) ⋎
  (row₄ r 2 fun a h t u =>
    (someF fun i => t ≐ node 0 i (N 0) ⋏
      ((i ≺ₐ h ⋏ u ≐ t) ⋎ (two fun j v => i ≐ h +ₐ j ⋏ lookup H a j v ⋏ H 1 [v,u]))) ⋎
    (t ≐ zeroCode ⋏ u ≐ t) ⋎
    (two fun x y => t ≐ succCode x ⋏ u ≐ succCode y ⋏ H 2 [a,h,x,y]) ⋎
    (four fun x y z w => H 2 [a,h,x,z] ⋏ H 2 [a,h,y,w] ⋏
      anyOf [3,4,5] fun k => t ≐ node k x y ⋏ u ≐ node k z w)) ⋎
  (row₄ r 3 fun a h p q =>
    (p ≐ node 10 (N 0) (N 0) ⋏ q ≐ p) ⋎
    (four fun x y z w =>
      let same := fun k => p ≐ node k x y ⋏ q ≐ node k z w
      (anyOf [6,7] same ⋏ H 2 [a,h,x,z] ⋏ H 2 [a,h,y,w]) ⋎
      (anyOf [8,9] same ⋏ H 3 [a,h,x,z] ⋏ H 3 [a,h,y,w]) ⋎
      (anyOf [11,12] same ⋏ H 2 [a,h,x,z] ⋏ H 3 [a,inc h,y,w])))

/-- Successful substitution checks precisely the slot bounds at length |a|. -/
def instanceGraph (b a u : T) : F :=
  three fun k p q => b ≐ cons k p ⋏ u ≐ cons k q ⋏ trace substRule 3 [a,k,p,q]
def formSigma (b a : T) := someF fun u => instanceGraph b a u

def bitValue (v : T) (p : F) :=
  (v ≐ N 0 ⋎ v ≐ N 1) ⋏ (v ≐ N 1 ⟺ p)

def termEval : Rule := fun H r => row₃ r 1 fun a t v =>
  (someF fun i => t ≐ node 0 i (N 0) ⋏ lookup H a i v) ⋎
  (t ≐ zeroCode ⋏ v ≐ N 0) ⋎
  (two fun x u => t ≐ succCode x ⋏ H 1 [a,x,u] ⋏ v ≐ inc u) ⋎
  (four fun x y u w => H 1 [a,x,u] ⋏ H 1 [a,y,w] ⋏
    ((t ≐ node 3 x y ⋏ v ≐ u +ₐ w) ⋎ (t ≐ node 4 x y ⋏ v ≐ u *ₐ w) ⋎
      (t ≐ node 5 x y ⋏ v ≐ u ^ₐ w)))

/-- Every value in a bounded interval must have a recorded result, including
the cases where a single true or false child would decide the answer. -/
def boundedEval : Rule := fun H r => row₃ r 2 fun a p v =>
  (p ≐ node 10 (N 0) (N 0) ⋏ v ≐ N 0) ⋎
  (four fun x y u w =>
    (H 1 [a,x,u] ⋏ H 1 [a,y,w] ⋏
      ((p ≐ node 6 x y ⋏ bitValue v (u ≐ w)) ⋎ (p ≐ node 7 x y ⋏ bitValue v (u ≺ₐ w)))) ⋎
    (H 2 [a,x,u] ⋏ H 2 [a,y,w] ⋏
      ((p ≐ node 8 x y ⋏ bitValue v (u ≐ N 1 ⟹ w ≐ N 1)) ⋎
       (p ≐ node 9 x y ⋏ bitValue v (u ≐ N 1 ⋏ w ≐ N 1))))) ⋎
  (three fun t q l =>
    let yes := fun i => H 2 [cons i a,q,N 1]
    H 1 [a,t,l] ⋏ (everyLt l fun i => yes i ⋎ H 2 [cons i a,q,N 0]) ⋏
    ((p ≐ node 11 t q ⋏ bitValue v (everyLt l yes)) ⋎
     (p ≐ node 12 t q ⋏ bitValue v (someLt l yes))))

def evalRule : Rule := fun H r => dropRule H r ⋎ termEval H r ⋎ boundedEval H r ⋎
  (row₂ r 3 fun b a => three fun k p s =>
    b ≐ cons k p ⋏ H 0 [s,k,a] ⋏ H 2 [s,p,N 1])

/-- Dropping k witnesses from s recovers a, including for k = 0. -/
def truth (b a : T) := formSigma b a ⋏ trace evalRule 3 [b,a]

/-! ## Pure set syntax inside PA

A pure formula code is an arithmetic term. Its fields are a list of names
and/or subformulas as indicated by the five constructors below. A template Z
takes the first unused name. No set-theoretic operation is primitive here.
-/

def equal (x y : T) := tag 0 [x,y]
def member (x y : T) := tag 1 [x,y]
def negS (p : T) := tag 2 [p]
def impS (p q : T) := tag 3 [p,q]
def allS (x p : T) := tag 4 [x,p]
def andS (p q : T) := negS (impS p (negS q))
def orS (p q : T) := impS (negS p) q
def iffS (p q : T) := andS (impS p q) (impS q p)
def exS (x p : T) := negS (allS x (negS p))

abbrev Z := T → T
def eqZ (x y : T) : Z := fun _ => equal x y
def memZ (x y : T) : Z := fun _ => member x y
def notZ (p : Z) : Z := fun i => negS (p i)
def joinZ (op : T → T → T) (p q : Z) : Z := fun i => op (p i) (q i)
def allZ (p : T → Z) : Z := fun i => allS i (p i (inc i))
def exZ (p : T → Z) : Z := fun i => exS i (p i (inc i))
def all₂ (p : T → T → Z) := allZ fun x => allZ (p x)
def all₃ (p : T → T → T → Z) := allZ fun x => all₂ (p x)
def ex₂ (p : T → T → Z) := exZ fun x => exZ (p x)
def ex₃ (p : T → T → T → Z) := exZ fun x => ex₂ (p x)

local infix:50 " ≡ₛ " => eqZ
local infix:50 " ∈ₛ " => memZ
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:35 " ∨ₛ " => joinZ orS
local infixr:30 " →ₛ " => joinZ impS
local infix:25 " ↔ₛ " => joinZ iffS

def onSet (a : T) (p : T → Z) := allZ fun x => x ∈ₛ a →ₛ p x
def inSet (a : T) (p : T → Z) := exZ fun x => x ∈ₛ a ∧ₛ p x
def subSet (a b : T) := onSet a fun x => x ∈ₛ b
def emptyZ (a : T) := allZ fun x => notZ (x ∈ₛ a)
def succZ (a b : T) := allZ fun x => x ∈ₛ b ↔ₛ x ∈ₛ a ∨ₛ x ≡ₛ a
def pairZ (p x y : T) := allZ fun z => z ∈ₛ p ↔ₛ z ≡ₛ x ∨ₛ z ≡ₛ y
def ordered (p x y : T) :=
  ex₂ fun u v => pairZ u x x ∧ₛ pairZ v x y ∧ₛ pairZ p u v
def atZ (f x y : T) := inSet f fun p => ordered p x y

def functionOn (f D : T) :=
  (onSet f fun p => inSet D fun x => exZ fun y => ordered p x y) ∧ₛ
  (onSet D fun x => exZ fun y => atZ f x y ∧ₛ (allZ fun z => atZ f x z →ₛ y ≡ₛ z))
def maps (f D R : T) :=
  functionOn f D ∧ₛ (all₂ fun x y => atZ f x y →ₛ y ∈ₛ R)

def inductiveSet (a : T) :=
  inSet a emptyZ ∧ₛ (onSet a fun x => inSet a (succZ x))
def natZ (x : T) := allZ fun a => inductiveSet a →ₛ x ∈ₛ a
def omegaZ (w : T) := allZ fun x => x ∈ₛ w ↔ₛ natZ x

/-- Finite recursion on y, giving z after y steps. -/
def iterateZ (base : T → Z) (next : T → T → Z) (y z : T) :=
  ex₃ fun D f o => succZ y D ∧ₛ functionOn f D ∧ₛ emptyZ o ∧ₛ
    (exZ fun b => base b ∧ₛ atZ f o b) ∧ₛ atZ f y z ∧ₛ
    (onSet y fun i => ex₃ fun j u v =>
      succZ i j ∧ₛ atZ f i u ∧ₛ atZ f j v ∧ₛ next u v)
def addZ (x : T) := iterateZ (eqZ x) succZ
def mulZ (x : T) := iterateZ emptyZ (fun u v => addZ u x v)
def powZ (x : T) := iterateZ (fun b => exZ fun o => emptyZ o ∧ₛ succZ o b)
  (fun u v => mulZ u x v)

/-! ## Translation of a closed arithmetic block

At depth h, slot i is set name h-1-i. A value graph with output z ≥ h
uses only larger names for its local variables. The two inputs of a binary
operation are evaluated in separate scopes. -/

def valueRule : Rule := fun H r => row₄ r 0 fun h t z f =>
  let x := inc z
  let y := inc x
  let fresh := inc y
  no (z ≺ₐ h) ⋏
    ((two fun i j => t ≐ node 0 i (N 0) ⋏ inc (i +ₐ j) ≐ h ⋏ f ≐ equal z j) ⋎
     (t ≐ zeroCode ⋏ f ≐ emptyZ z x) ⋎
     (two fun u g => t ≐ succCode u ⋏ H 0 [h,u,x,g] ⋏
       f ≐ exS x (andS g (succZ x z y))) ⋎
     (four fun u v g l =>
       let op := fun (k : Nat) (R : T → T → T → Z) =>
         t ≐ node k u v ⋏ f ≐ exS x (exS y (andS g (andS l (R x y z fresh))))
       H 0 [h,u,x,g] ⋏ H 0 [h,v,y,l] ⋏ (op 3 addZ ⋎ op 4 mulZ ⋎ op 5 powZ)))

def matrixRule : Rule := fun H r => row₃ r 1 fun h p f =>
  let x := h
  let y := inc h
  let fresh := inc y
  (p ≐ node 10 (N 0) (N 0) ⋏ f ≐ negS (allS x (equal x x))) ⋎
  (four fun u v g l =>
    let atom := fun (k : Nat) (a : T) =>
      p ≐ node k u v ⋏ f ≐ exS x (exS y (andS g (andS l a)))
    let guard := andS (natZ x fresh) (member x y)
    (H 0 [h,u,x,g] ⋏ H 0 [h,v,y,l] ⋏
      (atom 6 (equal x y) ⋎ atom 7 (member x y))) ⋎
    (H 1 [h,u,g] ⋏ H 1 [h,v,l] ⋏
      ((p ≐ node 8 u v ⋏ f ≐ impS g l) ⋎ (p ≐ node 9 u v ⋏ f ≐ andS g l))) ⋎
    (H 0 [h,u,y,g] ⋏ H 1 [inc h,v,l] ⋏
      ((p ≐ node 11 u v ⋏ f ≐ exS y (andS g (allS x (impS guard l)))) ⋎
       (p ≐ node 12 u v ⋏ f ≐ exS y (andS g (exS x (andS guard l)))))))

def translationRule : Rule := fun H r => valueRule H r ⋎ matrixRule H r ⋎
  (row₃ r 2 fun h b f => two fun k p => b ≐ cons k p ⋏
    ((k ≐ N 0 ⋏ H 1 [h,p,f]) ⋎ (two fun j g =>
      k ≐ inc j ⋏ H 2 [inc h,cons j p,g] ⋏ f ≐ exS h (andS (natZ h (inc h)) g))))

def translate (b f : T) := trace translationRule 2 [N 0,b,f]

/-! ## ZF in the pure language -/

def fixedZF : List Z := [
  all₂ fun a b => (allZ fun x => x ∈ₛ a ↔ₛ x ∈ₛ b) →ₛ a ≡ₛ b,
  exZ emptyZ,
  all₂ fun x y => exZ fun p => pairZ p x y,
  allZ fun a => exZ fun u => allZ fun x => x ∈ₛ u ↔ₛ (inSet a fun b => x ∈ₛ b),
  allZ fun a => exZ fun p => allZ fun x => x ∈ₛ p ↔ₛ subSet x a,
  exZ inductiveSet,
  allZ fun a => notZ (emptyZ a) →ₛ (inSet a fun x => onSet x fun y => notZ (y ∈ₛ a)) ]

/-- The matrix p uses names below h. Names 0 and 1 are the input and
output of replacement. All other free names are parameters. -/
def separation (h p : T) :=
  let a := h +ₐ N 2
  let b := inc a
  allS a (exS b (allS (N 0)
    (iffS (member (N 0) b) (andS (member (N 0) a) p))))

def replacement (h p : T) :=
  let x := N 0
  let y := N 1
  let a := h +ₐ N 2
  let b := inc a
  let t := inc b
  let unique := exS y (andS p (exS t (andS (equal t y)
    (allS y (impS p (equal y t))))))
  let image := iffS (member y b) (exS x (andS (member x a) p))
  allS a (impS (allS x (impS (member x a) unique)) (exS b (allS y image)))

/-! ## The single pure formula E(m)

The hierarchy runs through the endpoint. The index-zero stage is empty,
and stage i consists of the subsets of some earlier stage. -/

def transZ (a : T) := onSet a fun b => subSet b a
def ordinal (a : T) := transZ a ∧ₛ onSet a transZ ∧ₛ
  (onSet a fun x => onSet a fun y => x ∈ₛ y ∨ₛ x ≡ₛ y ∨ₛ y ∈ₛ x)
def limitZ (a : T) := ordinal a ∧ₛ notZ (emptyZ a) ∧ₛ
  (onSet a fun i => inSet a fun j => i ∈ₛ j)
def level (l V : T) := ex₂ fun D f =>
  succZ l D ∧ₛ functionOn f D ∧ₛ atZ f l V ∧ₛ
  (all₂ fun i a => atZ f i a →ₛ (allZ fun x =>
    x ∈ₛ a ↔ₛ (inSet i fun j => exZ fun b => atZ f j b ∧ₛ subSet x b)))

/-- Internal syntax in the set universe. Use nested Kuratowski pairs with
finite ordinal tags. Quantifiers can rebind any of the n names. -/
def finiteZ : Nat → T → Z
  | 0, x => emptyZ x
  | k+1, x => exZ fun y => finiteZ k y ∧ₛ succZ y x
def unaryZ (k : Nat) (p a : T) := exZ fun t => finiteZ k t ∧ₛ ordered p t a
def binaryZ (k : Nat) (p a b : T) := exZ fun u => ordered u a b ∧ₛ unaryZ k p u

def closedUnder (n L : T) :=
  (all₃ fun i j p => i ∈ₛ n ∧ₛ j ∈ₛ n ∧ₛ (binaryZ 0 p i j ∨ₛ binaryZ 1 p i j) →ₛ p ∈ₛ L) ∧ₛ
  (all₂ fun a p => a ∈ₛ L ∧ₛ unaryZ 2 p a →ₛ p ∈ₛ L) ∧ₛ
  (all₃ fun a b p => a ∈ₛ L ∧ₛ b ∈ₛ L ∧ₛ binaryZ 3 p a b →ₛ p ∈ₛ L) ∧ₛ
  (all₃ fun i a p => i ∈ₛ n ∧ₛ a ∈ₛ L ∧ₛ binaryZ 4 p i a →ₛ p ∈ₛ L)
def language (n L : T) :=
  closedUnder n L ∧ₛ (allZ fun M => closedUnder n M →ₛ subSet L M)

def atomClause (n R s : T) (k : Nat) (rel : T → T → Z) :=
  all₃ fun i j p => i ∈ₛ n ∧ₛ j ∈ₛ n ∧ₛ binaryZ k p i j →ₛ
    (atZ R p s ↔ₛ (ex₂ fun x y => atZ s i x ∧ₛ atZ s j y ∧ₛ rel x y))
def agreeExcept (i s t : T) :=
  all₂ fun j x => notZ (i ≡ₛ j) ∧ₛ atZ s j x →ₛ atZ t j x

/-- R is a relation on L and all assignments n → V, defined by Tarski recursion. -/
def satisfaction (n V L R : T) :=
  (onSet R fun u => inSet L fun p => exZ fun s => maps s n V ∧ₛ ordered u p s) ∧ₛ
  (allZ fun s => maps s n V →ₛ
    atomClause n R s 0 eqZ ∧ₛ atomClause n R s 1 memZ ∧ₛ
    (all₂ fun a p => a ∈ₛ L ∧ₛ unaryZ 2 p a →ₛ (atZ R p s ↔ₛ notZ (atZ R a s))) ∧ₛ
    (all₃ fun a b p => a ∈ₛ L ∧ₛ b ∈ₛ L ∧ₛ binaryZ 3 p a b →ₛ
      (atZ R p s ↔ₛ (atZ R a s →ₛ atZ R b s))) ∧ₛ
    (all₃ fun i a p => i ∈ₛ n ∧ₛ a ∈ₛ L ∧ₛ binaryZ 4 p i a →ₛ
      (atZ R p s ↔ₛ (allZ fun t => maps t n V ∧ₛ agreeExcept i s t →ₛ atZ R a t))))

def transport (e n s t : T) := onSet n fun i =>
  ex₂ fun x y => atZ s i x ∧ₛ atZ t i y ∧ₛ atZ e x y

def elementary (e V W : T) :=
  maps e V W ∧ₛ (allZ fun n => natZ n →ₛ
    (ex₃ fun L R U => language n L ∧ₛ satisfaction n V L R ∧ₛ satisfaction n W L U ∧ₛ
      (allZ fun s => maps s n V →ₛ (exZ fun t => maps t n W ∧ₛ transport e n s t ∧ₛ
        (onSet L fun p => atZ R p s ↔ₛ atZ U p t)))))

/-- u has domain m+1, including the final iterate, and range inside l.
Its first value is the least ordinal moved by the embedding. -/
def critical (e l m : T) := ex₂ fun D u =>
  succZ m D ∧ₛ maps u D l ∧ₛ
  (ex₂ fun o a => emptyZ o ∧ₛ atZ u o a ∧ₛ ordinal a ∧ₛ notZ (atZ e a a) ∧ₛ
    (onSet a fun b => atZ e b b)) ∧ₛ
  (onSet m fun i => ex₃ fun j x y =>
    succZ i j ∧ₛ atZ u i x ∧ₛ atZ u j y ∧ₛ atZ e x y)

def embedding (m : T) := natZ m ∧ₛ (ex₃ fun w l r =>
  omegaZ w ∧ₛ limitZ l ∧ₛ limitZ r ∧ₛ w ∈ₛ l ∧ₛ l ∈ₛ r ∧ₛ
  (ex₃ fun V W e => level l V ∧ₛ level r W ∧ₛ elementary e V W ∧ₛ critical e l m))

/-! ## Checking a Hilbert proof in the numeral scheme

A proof tape includes syntax certificates. The first three kinds of row
check (0) a strict name bound, (1) absence of a free name, and (2) safe
substitution of y for x with result q. Substitution can stop at any
subtree with no free x. It cannot carry a free occurrence under a binder
for y. Every theorem row independently requires a well-formed conclusion.
-/

def isAtom (p x y : T) := p ≐ equal x y ⋎ p ≐ member x y
def wfRule : Rule := fun H r => row₂ r 0 fun p h =>
  (two fun x y => isAtom p x y ⋏ x ≺ₐ h ⋏ y ≺ₐ h) ⋎
  (someF fun a => p ≐ negS a ⋏ H 0 [a,h]) ⋎
  (two fun a b => p ≐ impS a b ⋏ H 0 [a,h] ⋏ H 0 [b,h]) ⋎
  (two fun x a => p ≐ allS x a ⋏ x ≺ₐ h ⋏ H 0 [a,h])

def absentRule : Rule := fun H r => row₂ r 1 fun p x =>
  (two fun i j => isAtom p i j ⋏ no (i ≐ x) ⋏ no (j ≐ x)) ⋎
  (someF fun a => p ≐ negS a ⋏ H 1 [a,x]) ⋎
  (two fun a b => p ≐ impS a b ⋏ H 1 [a,x] ⋏ H 1 [b,x]) ⋎
  (two fun i a => p ≐ allS i a ⋏ (i ≐ x ⋎ H 1 [a,x]))

def replaceName (x y i u : T) := (i ≐ x ⋏ u ≐ y) ⋎ (no (i ≐ x) ⋏ u ≐ i)
def replaceRule : Rule := fun H r => row₄ r 2 fun p x y q =>
  let sub := fun a b => H 2 [a,x,y,b]
  (H 1 [p,x] ⋏ q ≐ p) ⋎
  (four fun i j u v => replaceName x y i u ⋏ replaceName x y j v ⋏
    ((p ≐ equal i j ⋏ q ≐ equal u v) ⋎ (p ≐ member i j ⋏ q ≐ member u v))) ⋎
  (two fun a b => p ≐ negS a ⋏ q ≐ negS b ⋏ sub a b) ⋎
  (four fun a b c d => p ≐ impS a b ⋏ q ≐ impS c d ⋏ sub a c ⋏ sub b d) ⋎
  (three fun i a b => p ≐ allS i a ⋏ q ≐ allS i b ⋏
    no (i ≐ x) ⋏ no (i ≐ y) ⋏ sub a b)

/-- Row 3 binds all potential parameter names, including unused ones.
Row 4 builds the pure numeral test at name x, alternating names 0 and 1
for successive predecessors. Name 2 is local to empty and successor. -/
def closureRule : Rule := fun H r => row₃ r 3 fun p h q =>
  (h ≐ N 0 ⋏ q ≐ p) ⋎ (two fun j a =>
    h ≐ inc j ⋏ H 3 [p,j,a] ⋏ q ≐ allS j a)
def numeralRule : Rule := fun H r => row₃ r 4 fun m x p =>
  x ≺ₐ N 2 ⋏ ((m ≐ N 0 ⋏ p ≐ emptyZ x (N 2)) ⋎
    (three fun k y a => m ≐ inc k ⋏ x +ₐ y ≐ N 1 ⋏ H 4 [k,y,a] ⋏
      p ≐ exS y (andS a (succZ y x (N 2)))))

def logical (H : Prior) (q : T) :=
  (two fun a b => q ≐ impS a (impS b a)) ⋎
  (three fun a b c => q ≐ impS (impS a (impS b c)) (impS (impS a b) (impS a c))) ⋎
  (two fun a b => q ≐ impS (impS (negS b) (negS a)) (impS a b)) ⋎
  (three fun x a b => H 1 [a,x] ⋏ q ≐ impS (allS x (impS a b)) (impS a (allS x b))) ⋎
  (someF fun x => q ≐ equal x x) ⋎
  (four fun a x y b => H 2 [a,x,y,b] ⋏
    (q ≐ impS (allS x a) b ⋎ q ≐ impS (equal x y) (impS a b)))

def zfAxiom (H : Prior) (q : T) :=
  (fixedZF.map (fun a => q ≐ a (N 0))).foldr eitherF (no (N 0 ≐ N 0)) ⋎
  (two fun p h => H 0 [p,h] ⋏ (H 3 [separation h p,h,q] ⋎ H 3 [replacement h p,h,q]))

/-- One row certifies one numeral m. There is no universal E axiom. -/
def scheme (H : Prior) (q : T) :=
  two fun m a => H 4 [m,N 0,a] ⋏ q ≐ exS (N 0) (andS a (embedding (N 0) (N 1)))

def theoremRow : Rule := fun H r => someF fun q =>
  let proved := fun a => H 5 [a]
  r ≐ tag 5 [q] ⋏ (someF fun h => H 0 [q,h]) ⋏
    (logical H q ⋎ zfAxiom H q ⋎ scheme H q ⋎
     (someF fun a => proved a ⋏ proved (impS a q)) ⋎
     (two fun x a => proved a ⋏ q ≐ allS x a))

def proofRule : Rule := fun H r =>
  wfRule H r ⋎ absentRule H r ⋎ replaceRule H r ⋎ closureRule H r ⋎
  numeralRule H r ⋎ theoremRow H r

def prfTE (d q : T) := tape proofRule d (tag 5 [q])

/-! ## Closed target -/

def checked (b a d : T) : F :=
  two fun u q => instanceGraph b a u ⋏ translate u q ⋏ prfTE d q

def RFN : Form 0 :=
  (each fun b => each fun a => each fun d =>
    formSigma b a ⋏ checked b a d ⟹ truth b a) 0

/-- Open challenge. Supply a PA derivation of the object-language equivalence. -/
theorem pa_equivalence : PA (Form.iff LT RFN) := by
  sorry

end LaverReflection
