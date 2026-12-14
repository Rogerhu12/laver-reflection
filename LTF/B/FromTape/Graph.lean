import LTF.B.FromTape.SourceRows

/-! Exact evaluation of the Challenge set templates on PA elements.
The arguments include the first unused name. The binary operations use
the left operand at the initial stage of addition and in the recursive
step of multiplication or exponentiation. -/
namespace LTF.B.FromTape.Translate.Graph
open LTF.A.Model
open Source (equal member negS impS allS andS orS iffS exS)
variable {M : Type} [Ops M]

abbrev Z (M : Type) := M → M

def eqZ (x y : M) : Z M := fun _ => equal x y
def memZ (x y : M) : Z M := fun _ => member x y
def notZ (p : Z M) : Z M := fun i => negS (p i)
def joinZ (op : M → M → M) (p q : Z M) : Z M := fun i => op (p i) (q i)
def allZ (p : M → Z M) : Z M := fun i => allS i (p i (S i))
def exZ (p : M → Z M) : Z M := fun i => exS i (p i (S i))
def ex₂ (p : M → M → Z M) := exZ fun x => exZ (p x)
def ex₃ (p : M → M → M → Z M) := exZ fun x => ex₂ (p x)

local infix:50 " ≡ₛ " => eqZ
local infix:50 " ∈ₛ " => memZ
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:35 " ∨ₛ " => joinZ orS
local infixr:30 " →ₛ " => joinZ impS
local infix:25 " ↔ₛ " => joinZ iffS

def onSet (a : M) (p : M → Z M) := allZ fun x => x ∈ₛ a →ₛ p x
def inSet (a : M) (p : M → Z M) := exZ fun x => x ∈ₛ a ∧ₛ p x
def emptyZ (a : M) := allZ fun x => notZ (x ∈ₛ a)
def succZ (a b : M) := allZ fun x => x ∈ₛ b ↔ₛ x ∈ₛ a ∨ₛ x ≡ₛ a
def pairZ (p x y : M) := allZ fun z => z ∈ₛ p ↔ₛ z ≡ₛ x ∨ₛ z ≡ₛ y
def ordered (p x y : M) :=
  ex₂ fun u v => pairZ u x x ∧ₛ pairZ v x y ∧ₛ pairZ p u v
def atZ (f x y : M) := inSet f fun p => ordered p x y

def functionOn (f D : M) :=
  (onSet f fun p => inSet D fun x => exZ fun y => ordered p x y) ∧ₛ
  (onSet D fun x => exZ fun y => atZ f x y ∧ₛ (allZ fun z => atZ f x z →ₛ y ≡ₛ z))

def inductiveSet (a : M) :=
  inSet a emptyZ ∧ₛ (onSet a fun x => inSet a (succZ x))
def natZ (x : M) := allZ fun a => inductiveSet a →ₛ x ∈ₛ a

/-- Finite recursion on y, giving z after y steps. -/
def iterateZ (base : M → Z M) (next : M → M → Z M) (y z : M) :=
  ex₃ fun D f o => succZ y D ∧ₛ functionOn f D ∧ₛ emptyZ o ∧ₛ
    (exZ fun b => base b ∧ₛ atZ f o b) ∧ₛ atZ f y z ∧ₛ
    (onSet y fun i => ex₃ fun j u v =>
      succZ i j ∧ₛ atZ f i u ∧ₛ atZ f j v ∧ₛ next u v)
def addZ (x : M) := iterateZ (eqZ x) succZ
def mulZ (x : M) := iterateZ emptyZ (fun u v => addZ u x v)
def powZ (x : M) := iterateZ (fun b => exZ fun o => emptyZ o ∧ₛ succZ o b)
  (fun u v => mulZ u x v)


def nextValue (z g : M) :=
  exS (S z) (andS g (succZ (S z) z (S (S z))))

def binaryValue (op : M → M → M → Z M) (z g k : M) :=
  let x := S z
  let y := S x
  exS x (exS y (andS g (andS k (op x y z (S y)))))

def restrict (h : M) := andS (natZ h (S (S h))) (member h (S h))
def univ (h g k : M) := exS (S h) (andS g (allS h (impS (restrict h) k)))
def exist (h g k : M) := exS (S h) (andS g (exS h (andS (restrict h) k)))
def binder (h g : M) := exS h (andS (natZ h (S h)) g)

end LTF.B.FromTape.Translate.Graph
