import LTF.B.ZF
import LTF.B.FromTape.Graph

/-! Fixed alphabet versions of the independent graph templates.
Only the binder counter and variable names have type Nat. The input
and output slots are 0, 1 and 2 and the first unused slot is 3. -/
namespace LTF.B.FromTape.GraphTemplate

abbrev Z := Nat → Fm

def eqZ (x y : Nat) : Z := fun _ => Fm.eq x y
def memZ (x y : Nat) : Z := fun _ => Fm.mem x y
def notZ (p : Z) : Z := fun i => Fm.neg (p i)
def joinZ (op : Fm → Fm → Fm) (p q : Z) : Z := fun i => op (p i) (q i)
def allZ (p : Nat → Z) : Z := fun i => Fm.all i (p i (i + 1))
def exZ (p : Nat → Z) : Z := fun i => ZFHelpers.exF i (p i (i + 1))
def ex₂ (p : Nat → Nat → Z) := exZ fun x => exZ (p x)
def ex₃ (p : Nat → Nat → Nat → Z) := exZ fun x => ex₂ (p x)

local infix:50 " ≡ₛ " => eqZ
local infix:50 " ∈ₛ " => memZ
local infixr:40 " ∧ₛ " => joinZ ZFHelpers.andF
local infixr:35 " ∨ₛ " => joinZ ZFHelpers.orF
local infixr:30 " →ₛ " => joinZ Fm.imp
local infix:25 " ↔ₛ " => joinZ ZFHelpers.iffF

def onSet (a : Nat) (p : Nat → Z) := allZ fun x => x ∈ₛ a →ₛ p x
def inSet (a : Nat) (p : Nat → Z) := exZ fun x => x ∈ₛ a ∧ₛ p x
def emptyZ (a : Nat) := allZ fun x => notZ (x ∈ₛ a)
def succZ (a b : Nat) := allZ fun x => x ∈ₛ b ↔ₛ x ∈ₛ a ∨ₛ x ≡ₛ a
def pairZ (p x y : Nat) := allZ fun z => z ∈ₛ p ↔ₛ z ≡ₛ x ∨ₛ z ≡ₛ y
def ordered (p x y : Nat) :=
  ex₂ fun u v => pairZ u x x ∧ₛ pairZ v x y ∧ₛ pairZ p u v
def atZ (f x y : Nat) := inSet f fun p => ordered p x y

def functionOn (f D : Nat) :=
  (onSet f fun p => inSet D fun x => exZ fun y => ordered p x y) ∧ₛ
  (onSet D fun x => exZ fun y => atZ f x y ∧ₛ (allZ fun z => atZ f x z →ₛ y ≡ₛ z))

def inductiveSet (a : Nat) :=
  inSet a emptyZ ∧ₛ (onSet a fun x => inSet a (succZ x))
def natZ (x : Nat) := allZ fun a => inductiveSet a →ₛ x ∈ₛ a

/-- Finite recursion on y, giving z after y steps. -/
def iterateZ (base : Nat → Z) (next : Nat → Nat → Z) (y z : Nat) :=
  ex₃ fun D f o => succZ y D ∧ₛ functionOn f D ∧ₛ emptyZ o ∧ₛ
    (exZ fun b => base b ∧ₛ atZ f o b) ∧ₛ atZ f y z ∧ₛ
    (onSet y fun i => ex₃ fun j u v =>
      succZ i j ∧ₛ atZ f i u ∧ₛ atZ f j v ∧ₛ next u v)
def addZ (x : Nat) := iterateZ (eqZ x) succZ
def mulZ (x : Nat) := iterateZ emptyZ (fun u v => addZ u x v)
def powZ (x : Nat) := iterateZ (fun b => exZ fun o => emptyZ o ∧ₛ succZ o b)
  (fun u v => mulZ u x v)


def plus := addZ 0 1 2 3
def times := mulZ 0 1 2 3
def power := powZ 0 1 2 3

end LTF.B.FromTape.GraphTemplate
