import LTF.LA34.Valuation
import LTF.B.Classify
import LTF.A.TruthEquation
import LTF.A.DefTerm

namespace LTF.LA34
open LTF.A.Model

variable {M : Type} [Ops M]

def negCode (x : M) := pair (num 2) (pair x (num 0))
def binaryCode (k : Nat) (x y : M) := pair (num k) (pair x (pair y (num 0)))

def Atoms (s c e : M) : Prop :=
  ∀ i j, (c = binaryCode 0 i j → ¬ mark s c e) ∧
    (c = binaryCode 1 i j → ¬ mark s c e)

def Connectives (p s c e : M) : Prop :=
  ∀ x, (c = negCode x → mark p x e ∧ (mark s c e ↔ ¬ mark s x e)) ∧
    (∀ y, c = binaryCode 3 x y →
      mark p x e ∧ mark p y e ∧ (mark s c e ↔ (mark s x e → mark s y e)))

def Binders (D : M → Prop) (b p s c e : M) : Prop :=
  ∀ i y, c = binaryCode 4 i y →
    (mark s c e → ∀ x, lt x b → D x →
      ∃ v, Update e i x v ∧ mark p y v ∧ mark s y v) ∧
    (¬ mark s c e → ∃ x, D x ∧
      ∃ v, Update e i x v ∧ mark p y v ∧ ¬ mark s y v)

def Diagram (D : M → Prop) (b p s : M) : Prop :=
  ∀ c e, mark p c e → Atoms s c e ∧ Connectives p s c e ∧ Binders D b p s c e

def Positive (D : M → Prop) (c e : M) : Prop :=
  ∀ b, ∃ p s, mark p c e ∧ mark s c e ∧ Diagram D b p s

def Assigned (D : M → Prop) (e : M) : Prop := ∀ j x, Value e j x → D x

def ValidAt (D : M → Prop) (c : M) : Prop :=
  ∀ e, Assigned D e → Positive D c e

end LTF.LA34
