import Init

/-!
# Laver tables and uniform reflection

Independent statement. The sole open theorem is at the end. Everything in its
type is syntax, including the computations with variable input codes.
-/

namespace LaverReflection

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

variable {m n : Nat}

abbrev Sub (n m : Nat) := Fin n → Term m
def Term.sub (s : Sub n m) : Term n → Term m
  | .var i => s i
  | .num k => .num k
  | .add x y => .add (x.sub s) (y.sub s)
  | .mul x y => .mul (x.sub s) (y.sub s)
  | .pow x y => .pow (x.sub s) (y.sub s)
def shift (n : Nat) : Sub n (n+1) := fun i => .var i.succ
def up (s : Sub n m) : Sub (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => (s i).sub (shift m))
def Form.sub {m n : Nat} (s : Sub n m) : Form n → Form m
  | .eq x y => .eq (x.sub s) (y.sub s)
  | .lt x y => .lt (x.sub s) (y.sub s)
  | .neg p => .neg (p.sub s)
  | .imp p q => .imp (p.sub s) (q.sub s)
  | .all p => .all (p.sub (up s))

def Form.inst (p : Form (n+1)) (t : Term n) := p.sub (Fin.cases t Term.var)
def Form.lift (p : Form n) := p.sub (shift n)
def Form.both (p q : Form n) : Form n := .neg (.imp p (.neg q))
def Form.iff (p q : Form n) := (p.imp q).both (q.imp p)
def Form.ex (p : Form (n+1)) : Form n := .neg (.all (.neg p))
def S (t : Term n) := t.add (.num 1)
def step (n : Nat) : Sub (n+1) (n+1) := Fin.cases (S (.var 0)) (shift n)

inductive Peano : {n : Nat} → Form n → Prop where
  | numeral {n : Nat} (j : Nat) : Peano (n := n) (.eq (.num (j+1)) (S (.num j)))
  | nz {n : Nat} (x : Term n) : Peano (.neg (.eq (S x) (.num 0)))
  | inj {n : Nat} (x y : Term n) : Peano (.imp (.eq (S x) (S y)) (.eq x y))
  | add0 {n : Nat} (x : Term n) : Peano (.eq (.add x (.num 0)) x)
  | addS {n : Nat} (x y : Term n) : Peano (.eq (.add x (S y)) (S (.add x y)))
  | mul0 {n : Nat} (x : Term n) : Peano (.eq (.mul x (.num 0)) (.num 0))
  | mulS {n : Nat} (x y : Term n) : Peano (.eq (.mul x (S y)) (.add (.mul x y) x))
  | pow0 {n : Nat} (x : Term n) : Peano (.eq (.pow x (.num 0)) (.num 1))
  | powS {n : Nat} (x y : Term n) : Peano (.eq (.pow x (S y)) (.mul (.pow x y) x))
  | order {n : Nat} (x y : Term n) : Peano (.iff (.lt x y)
      (.ex (.eq (y.sub (shift n)) (.add (x.sub (shift n)) (S (.var 0))))))
  | ind {n : Nat} (p : Form (n+1)) : Peano
      (.imp (p.inst (.num 0)) (.imp (.all (.imp p (p.sub (step n)))) (.all p)))

abbrev Context (n : Nat) := List (Form n)
def weaken (Γ : Context n) := Γ.map Form.lift

inductive Derives : {n : Nat} → Context n → Form n → Prop where
  | hyp {n : Nat} {Γ : Context n} {p} : p ∈ Γ → Derives Γ p
  | ax {n : Nat} {Γ : Context n} {p} : Peano p → Derives Γ p
  | weak {n : Nat} {Γ Δ : Context n} {p} : Derives Γ p → (∀ x, x ∈ Γ → x ∈ Δ) → Derives Δ p
  | intro {n : Nat} {Γ : Context n} {p q} : Derives (p :: Γ) q → Derives Γ (.imp p q)
  | mp {n : Nat} {Γ : Context n} {p q} : Derives Γ (.imp p q) → Derives Γ p → Derives Γ q
  | pair {n : Nat} {Γ : Context n} {p q} : Derives Γ p → Derives Γ q → Derives Γ (.both p q)
  | left {n : Nat} {Γ : Context n} {p q} : Derives Γ (.both p q) → Derives Γ p
  | right {n : Nat} {Γ : Context n} {p q} : Derives Γ (.both p q) → Derives Γ q
  | raa {n : Nat} {Γ : Context n} {p q} :
      Derives (.neg p :: Γ) q → Derives (.neg p :: Γ) (.neg q) → Derives Γ p
  | neg {n : Nat} {Γ : Context n} {p q} :
      Derives (p :: Γ) q → Derives (p :: Γ) (.neg q) → Derives Γ (.neg p)
  | gen {n : Nat} {Γ : Context n} {p} : Derives (weaken Γ) p → Derives Γ (.all p)
  | spec {n : Nat} {Γ : Context n} {p} : Derives Γ (.all p) → (t : Term n) → Derives Γ (p.inst t)
  | fresh {n : Nat} {Γ : Context n} {p} : Derives Γ (.all p) → Derives (weaken Γ) p
  | exI {n : Nat} {Γ : Context n} {p : Form (n+1)} (t : Term n) : Derives Γ (p.inst t) → Derives Γ (.ex p)
  | exE {n : Nat} {Γ : Context n} {p q} :
      Derives Γ (.ex p) → Derives (p :: weaken Γ) (Form.lift q) → Derives Γ q
  | refl {n : Nat} {Γ : Context n} (t : Term n) : Derives Γ (.eq t t)
  | subst {n : Nat} {Γ : Context n} (p : Form (n+1)) {t u} :
      Derives Γ (.eq t u) → Derives Γ (p.inst t) → Derives Γ (p.inst u)

def PA (p : Form 0) : Prop := Derives [] p

/-! ## Building closed arithmetic sentences

A binder introduced at depth i is slot n-1-i at depth n. The dummy case
outside its scope is unreachable in the builders below. -/

abbrev T := (n : Nat) → Term n
abbrev F := (n : Nat) → Form n
def slot (i : Nat) : T := fun n =>
  if h : i < n then .var ⟨n-1-i, by omega⟩ else .num 0
def N (k : Nat) : T := fun _ => .num k
def plus (x y : T) : T := fun n => .add (x n) (y n)
def times (x y : T) : T := fun n => .mul (x n) (y n)
def power (x y : T) : T := fun n => .pow (x n) (y n)
def inc (x : T) := plus x (N 1)
def eqn (x y : T) : F := fun n => .eq (x n) (y n)
def less (x y : T) : F := fun n => .lt (x n) (y n)
def no (p : F) : F := fun n => .neg (p n)
def both (p q : F) : F := fun n => .both (p n) (q n)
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

/-- A shift j < d fails to be a period at some column b. -/
def mismatch (d c j : T) : F :=
  let exD := someLt d
  let R := cell d c (N 1)
  exD fun b => exD fun t => exD fun x => exD fun y =>
    (b +ₐ j ≐ t ⋎ b +ₐ j ≐ d +ₐ t) ⋏ R b x ⋏ R t y ⋏ no (x ≐ y)

def LT : Form 0 :=
  (each fun k => someF fun n => someF fun c =>
    let d := N 2 ^ₐ n
    let h := N 2 ^ₐ k
    N 0 ≺ₐ n ⋏ c ≺ₐ inc d ^ₐ (d *ₐ d) ⋏ valid d c ⋏ no (d ≺ₐ h) ⋏
    everyLt h fun j => N 0 ≺ₐ j ⟹ mismatch d c j) 0

end LaverReflection
