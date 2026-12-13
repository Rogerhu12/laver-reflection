import LTF.A.Relations

/-! The three sorts of simultaneous substitution judgments in a PA model. -/
namespace LTF.A.Model.Inst
variable {M : Type} [Ops M]

def key (k x d y : M) := pair k (pair x (pair d y))
def Has (s k x d y : M) := bit s (key k x d y)

def Two (s : M) (k l r j : Nat) (x d y : M) : Prop :=
  ∃ u v w z, x = node k u v ∧ y = node k w z ∧
    Has s (num l) u d w ∧ Has s (num r) v (add d (num j)) z

def NS (s x d y : M) : Prop :=
  (x = num 0 ∧ y = node 1 (num 0) (num 0)) ∨
  ∃ i z, x = S i ∧ y = node 2 z (num 0) ∧ Has s (num 0) i d z

def TS (a s x d y : M) : Prop :=
  (∃ i, x = node 0 i (num 0) ∧ ((lt i d ∧ y = x) ∨
    (∃ j z, i = add d j ∧ Gets a j z ∧ Has s (num 0) z d y))) ∨
  (x = node 1 (num 0) (num 0) ∧ y = x) ∨
  (∃ u v, x = node 2 u (num 0) ∧ y = node 2 v (num 0) ∧ Has s (num 1) u d v) ∨
  Two s 3 1 1 0 x d y ∨ Two s 4 1 1 0 x d y ∨ Two s 5 1 1 0 x d y

def BS (s x d y : M) : Prop :=
  (x = node 10 (num 0) (num 0) ∧ y = x) ∨
  Two s 6 1 1 0 x d y ∨ Two s 7 1 1 0 x d y ∨
  Two s 8 2 2 0 x d y ∨ Two s 9 2 2 0 x d y ∨
  Two s 11 1 2 1 x d y ∨ Two s 12 1 2 1 x d y

def Step (a s k x d y : M) : Prop :=
  (k = num 0 ∧ NS s x d y) ∨ (k = num 1 ∧ TS a s x d y) ∨ (k = num 2 ∧ BS s x d y)

def Valid (a s : M) : Prop := ∀ k x d y, Has s k x d y → Step a s k x d y
def Cert (a k x d y : M) : Prop := ∃ s, Valid a s ∧ Has s k x d y

end LTF.A.Model.Inst
