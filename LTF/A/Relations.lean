import LTF.A.Model

/-! The relations tested by the arithmetic graphs in an arbitrary model. -/
namespace LTF.A.Model
variable {M : Type} [Ops M]

def DropClosed (a s : M) :=
  mark s (num 0) a ∧ ∀ j, lt j a → ∀ x, lt x a → ∀ y, lt y a →
    lt (pair x y) (S a) → mark s j (pair x y) → mark s (S j) y

def Drops (a i b : M) :=
  lt i (S a) ∧ lt b (S a) ∧ ∀ s, lt s (pow (num 2) (pair (S a) (S a))) →
    DropClosed a s → mark s i b

def Gets (a i x : M) := ∃ y, lt y a ∧ Drops a i (pair x y)

def TStep (R : M → M → Prop) (a c v x y u w : M) : Prop :=
  (c = node 1 (num 0) (num 0) ∧ v = num 0) ∨
  (c = node 0 x (num 0) ∧ Gets a x v) ∨
  (R x u ∧ ((c = node 2 x (num 0) ∧ v = S u) ∨
    (R y w ∧ ((c = node 3 x y ∧ v = add u w) ∨
              (c = node 4 x y ∧ v = mul u w) ∨
              (c = node 5 x y ∧ v = pow u w)))))

def TClosed (B s a : M) : Prop :=
  ∀ c, lt c B → ∀ v, lt v B → ∀ x, lt x B → ∀ y, lt y B →
    ∀ u, lt u B → ∀ w, lt w B → TStep (mark s) a c v x y u w → mark s c v

def TB (B c a v : M) : Prop :=
  lt c B ∧ lt v B ∧ ∀ s, lt s (pow (num 2) (pair B B)) → TClosed B s a → mark s c v

def Value (s u c a : M) (P : Prop) := mark s c a ∧ (mark u c a ↔ P)
def Rule (B s u c a : M) (P : Prop) := lt c B → Value s u c a P

def Atomic (B s u a x y : M) : Prop :=
  ∀ v w, TB B x a v → TB B y a w →
    Rule B s u (node 6 x y) a (v = w) ∧ Rule B s u (node 7 x y) a (lt v w)

def Binary (B s u a x y : M) : Prop :=
  mark s x a → mark s y a →
    Rule B s u (node 8 x y) a (mark u x a → mark u y a) ∧
    Rule B s u (node 9 x y) a (mark u x a ∧ mark u y a)

def Binder (B s u a x y : M) : Prop :=
  ∀ v, TB B x a v →
    (∀ i, lt i (S v) → lt (pair i a) B ∧ mark s y (pair i a)) →
      Rule B s u (node 11 x y) a (∀ i, lt i v → mark u y (pair i a)) ∧
      Rule B s u (node 12 x y) a (∃ i, lt i v ∧ mark u y (pair i a))

def Closed (B s u : M) : Prop :=
  ∀ a, lt a B →
    Rule B s u (node 10 (num 0) (num 0)) a False ∧
    ∀ x, lt x B → ∀ y, lt y B → Atomic B s u a x y ∧ Binary B s u a x y ∧ Binder B s u a x y

def Holds (c a : M) : Prop :=
  ∃ B, lt c B ∧ lt a B ∧ ∀ s, lt s (pow (num 2) (pair B B)) →
    ∀ u, lt u (pow (num 2) (pair B B)) → Closed B s u → mark s c a ∧ mark u c a

end LTF.A.Model
