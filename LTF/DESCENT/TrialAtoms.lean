import LTF.DESCENT.TrialTrace
import LTF.DESCENT.Code

/-! The two canonical slots are only observation addresses. An atom
with arbitrary variable numbers and assignment is related to the same
observation by the actual lookup relation, including its default. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.TOP2.Branch (Late Read Traced)
variable {M : Type} [Ops M] [IsPA M] {V : M → Prop} {k u x y z i j e : M}

def address (tag : Nat) (x y : M) :=
  pair (LTF.H6.Diagonal.atom tag (num 0) (num 1)) (pair x (pair y (num 0)))

def E (V : M → Prop) (x y : M) := V (address 0 x y)
def R (V : M → Prop) (x y : M) := V (address 1 x y)

structure Atomic (V : M → Prop) : Prop where
  eqAt : ∀ i j e x y, Lookup e i x → Lookup e j y → (V (pair (equal i j) e) ↔ E V x y)
  memAt : ∀ i j e x y, Lookup e i x → Lookup e j y → (V (pair (member i j) e) ↔ R V x y)
  equiv : Equivalence (E V)
  congr : ∀ {x y a b}, E V x a → E V y b → (R V x y ↔ R V a b)

theorem addressDef (tag : Nat) (d : Definable V) :
    Definable₂ (fun x y => V (address tag x y)) :=
  app₁ d (dt_pair (dt_const _) (dt_pair (dt_var 0) (dt_pair (dt_var 1) (dt_const _))))

theorem eqDef (d : Definable V) : Definable₂ (E V) := addressDef 0 d
theorem memDef (d : Definable V) : Definable₂ (R V) := addressDef 1 d

def Observed (tag : Nat) (k : M) (V : M → Prop) :=
  ∀ i j e x y, Lookup e i x → Lookup e j y →
    lt (pair (LTF.H6.Diagonal.atom tag i j) e) k → lt (address tag x y) k →
      (V (pair (LTF.H6.Diagonal.atom tag i j) e) ↔ V (address tag x y))

def Reflex (k : M) (V : M → Prop) := ∀ x, lt (address 0 x x) k → E V x x

def Swap (k : M) (V : M → Prop) := ∀ x y,
  lt (address 0 x y) k → lt (address 0 y x) k → E V x y → E V y x

def ChainEq (k : M) (V : M → Prop) := ∀ x y z,
  lt (address 0 x y) k → lt (address 0 y z) k → lt (address 0 x z) k →
    E V x y → E V y z → E V x z

def LeftMem (k : M) (V : M → Prop) := ∀ x y z,
  lt (address 0 x y) k → lt (address 1 x z) k → lt (address 1 y z) k →
    E V x y → R V x z → R V y z

def RightMem (k : M) (V : M → Prop) := ∀ x y z,
  lt (address 0 x y) k → lt (address 1 z x) k → lt (address 1 z y) k →
    E V x y → R V z x → R V z y

def Diagram (k : M) (V : M → Prop) :=
  Logical k V ∧ Observed 0 k V ∧ Observed 1 k V ∧ Reflex k V ∧ Swap k V ∧
    ChainEq k V ∧ LeftMem k V ∧ RightMem k V

end LTF.DESCENT.Trial
