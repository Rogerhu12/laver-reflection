import LTF.GROWTH.Records
import LT.LTForm

/-! A concrete bounded verifier for deterministic register programs.
Program e = (R, n, b, D) uses n instructions of four digits each in
base b. Record c = (steps, u, C) stores steps+1 complete configurations
in base u. Each configuration contains the instruction address followed
by all R registers. The two bases need not coincide. -/
namespace LTF.GROWTH.Machine
open Laver.Arith (BForm digitF PA)
open LaverReflection (T slot N plus inc times power cons)
abbrev B := (n : Nat) → BForm n

def eq (x y : T) : B := fun n => .eq (x n) (y n)
def lt (x y : T) : B := fun n => .lt (x n) (y n)
def both (p q : B) : B := fun n => .and (p n) (q n)
def either (p q : B) : B := fun n => .imp (.neg (p n)) (q n)
def ifThen (p q : B) : B := fun n => .imp (p n) (q n)
def neg (p : B) : B := fun n => .neg (p n)
def someBelow (u : T) (p : T → B) : B := fun n => .ex (u n) (p (slot n) (n+1))
def allBelow (u : T) (p : T → B) : B := fun n => .all (u n) (p (slot n) (n+1))
def digit (b d i v : T) : B := fun n => digitF (b n) (d n) (i n) (v n)

local infix:50 " ≐ " => eq
local infix:50 " ≺ₐ " => lt
local infixr:40 " ⋏ " => both
local infixr:35 " ⋎ " => either
local infixr:30 " ⟹ " => ifThen

/-- 0 halts, 1 increments r and jumps to j, 2 jumps to j at zero and
otherwise decrements r and jumps to h. Unused operands must be in range. -/
def instruction (b D i o r j h : T) : B :=
  let a := times (N 4) i
  digit b D a o ⋏ digit b D (plus a (N 1)) r ⋏
    digit b D (plus a (N 2)) j ⋏ digit b D (plus a (N 3)) h

def fetch (R n b D i : T) (p : T → T → T → T → B) : B :=
  someBelow (N 3) fun o => someBelow R fun r => someBelow n fun j => someBelow n fun h =>
    instruction b D i o r j h ⋏ p o r j h

def program (e R n b D : T) : B :=
  e ≐ cons R (cons n (cons b D)) ⋏ N 0 ≺ₐ R ⋏ N 0 ≺ₐ n ⋏
    N 1 ≺ₐ b ⋏ D ≺ₐ power b (times (N 4) n) ⋏
    (allBelow n fun i => fetch R n b D i fun _ _ _ _ => N 0 ≐ N 0)

def pc (R u C i a : T) := digit u C (times (inc R) i) a
def reg (R u C i r v : T) := digit u C (plus (times (inc R) i) (inc r)) v

def initial (R u C x : T) : B :=
  pc R u C (N 0) (N 0) ⋏ reg R u C (N 0) (N 0) x ⋏
    (allBelow R fun a => N 0 ≺ₐ a ⟹ reg R u C (N 0) a (N 0))

def untouched (R u C i r : T) :=
  allBelow R fun a => neg (a ≐ r) ⟹
    someBelow u fun v => reg R u C i a v ⋏ reg R u C (inc i) a v

def action (R u C i o r j h v : T) : B :=
  (o ≐ N 1 ⋏ pc R u C (inc i) j ⋏ reg R u C (inc i) r (inc v)) ⋎
  (o ≐ N 2 ⋏
    ((v ≐ N 0 ⋏ pc R u C (inc i) j ⋏ reg R u C (inc i) r (N 0)) ⋎
      (someBelow v fun w =>
        v ≐ inc w ⋏ pc R u C (inc i) h ⋏ reg R u C (inc i) r w)))

def step (R n b D u C i : T) : B :=
  someBelow n fun a => pc R u C i a ⋏ (fetch R n b D a fun o r j h =>
    untouched R u C i r ⋏ (someBelow u fun v => reg R u C i r v ⋏ action R u C i o r j h v))

def finish (R n b D u C t z : T) : B :=
  someBelow n fun a => pc R u C t a ⋏ digit b D (times (N 4) a) (N 0) ⋏
    reg R u C t (N 0) z

def history (c R n b D x z t u C : T) : B :=
  c ≐ cons t (cons u C) ⋏ N 1 ≺ₐ u ⋏ C ≺ₐ power u (times (inc R) (inc t)) ⋏
    initial R u C x ⋏ (allBelow t (step R n b D u C)) ⋏ finish R n b D u C t z

def run (e x c z : T) : B :=
  someBelow e fun R => someBelow e fun n => someBelow e fun b => someBelow e fun D =>
    program e R n b D ⋏ (someBelow c fun t => someBelow c fun u => someBelow c fun C =>
      history c R n b D x z t u C)

def verifier : BForm 4 := run (slot 0) (slot 1) (slot 2) (slot 3) 4

def programBound := Record.RecordBound verifier HUGE.prfHuge

theorem bound (finite : FiniteWitness) (small : SmallTrial)
    (measures : HUGE.Measures) (choice : HUGE.ChoiceRemoval) :
    PA programBound :=
  Record.hugeRecords verifier finite small measures choice

#print axioms bound
end LTF.GROWTH.Machine
