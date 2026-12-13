import LTF.Endpoint.Fixed

/-! The arithmetic data of both sparse masks in an arbitrary PA model. -/
namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
variable {M : Type} [Ops M]

def negCode (x : M) := pair (num 2) (pair x (num 0))
def binCode (tag : Nat) (x y : M) := pair (num tag) (pair x (pair y (num 0)))

def Value (v i x : M) := ¬ Gets v i x → (¬ ∃ y, Gets v i y) ∧ x = num 1
def Update (e i x v : M) :=
  Value v i x ∧ ∀ j, j ≠ i → ∀ y, Value e j y → Value v j y

def Atom (s c e : M) :=
  ∀ i j x y, Value e i x → Value e j y →
    (c = binCode 0 i j → (mark s c e ↔ False)) ∧
    (c = binCode 1 i j → (mark s c e ↔ False))

def Connectives (p s c e : M) :=
  ∀ x, (c = negCode x → mark p x e ∧ (mark s c e ↔ ¬mark s x e)) ∧
    (∀ y, c = binCode 3 x y →
      mark p x e ∧ mark p y e ∧ (mark s c e ↔ (mark s x e → mark s y e)))

def Binder (b p s c e : M) :=
  ∀ i y, c = binCode 4 i y →
    (mark s c e → ∀ x, lt x b → ∃ v, Update e i x v ∧ mark p y v ∧ mark s y v) ∧
    (¬mark s c e → ∃ x v, Update e i x v ∧ mark p y v ∧ ¬mark s y v)

def Diagram (b p s : M) := ∀ c v, mark p c v →
  Atom s c v ∧ Connectives p s c v ∧ Binder b p s c v

def Positive (q e : M) := ∀ b, ∃ p s, mark p q e ∧ mark s q e ∧ Diagram b p s

theorem hasValue (v i : M) : ∃ x, Value v i x := by
  by_cases h : ∃ x, Gets v i x
  · obtain ⟨x,h⟩ := h
    exact ⟨x,fun bad => (bad h).elim⟩
  exact ⟨num 1,fun _ => ⟨h,rfl⟩⟩

end LTF.LA5
