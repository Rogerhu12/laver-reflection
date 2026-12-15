import LTF.TOP3.SyntaxProfile

/-! Equal profiles induce a partial bijection between labels.
The same relation works for both subtrees and for a binder. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
open LTF.TOP3.Run (left right)
variable {M : Type} [Ops M] [IsPA M] {m c a b t n p i j x y : M}
  {R : M → M → Prop}

def Aligned (R : M → M → Prop) (m c a : M) :=
  ∀ n p, Place m n p → ∀ x y, visit c n p = x → visit a n p = y →
    R x y ∧ ∀ j, lt j (num 5) → (Shape x j ↔ Shape y j)

def Matching (m c a x y : M) :=
  ∃ n p, Place m n p ∧ visit c n p = x ∧ visit a n p = y

theorem matchingDef (m c a : M) : Definable₂ (Matching m c a) := by
  unfold Definable₂ Matching Place spread le
  repeat' first
    | apply visitDef
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_pow
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem alignedDef (d : Definable₂ R) :
    Definable₄ (fun m c a (_ : M) => Aligned R m c a) := by
  have f := shapeDef (M := M)
  unfold Definable₄ Aligned Place spread le S
  repeat' first
    | apply visitDef
    | apply app₂ f
    | apply app₂ d
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_iff
    | apply dp_lt
    | apply dp_eq
    | apply dt_pow
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem aligned (u : Records m c t) (v : Records m a t) : Aligned (Matching m c a) m c a := by
  intro n p h x y f g
  refine ⟨⟨n,p,h,f,g⟩,?_⟩
  intro j z
  rw [← f,← g,← readTag u h z,← readTag v h z]

theorem bijective (u : Records m c t) (v : Records m a t)
    (h : Matching m c a x y) (k : Matching m c a i j) : x = i ↔ y = j := by
  obtain ⟨n,p,e,rfl,rfl⟩ := h
  obtain ⟨l,q,d,rfl,rfl⟩ := k
  rw [← readEquality u e d,← readEquality v e d]

namespace Aligned

theorem tags (h : Aligned R m c a) (e : lt i (num 5)) : Shape c i ↔ Shape a i :=
  (h _ _ (Place.root m) _ _ (root ..) (root ..)).2 i e

theorem first (h : Aligned R m c a) : R (left c) (left a) := by
  have f := h _ _ (Place.first m) _ _ rfl rfl
  rw [visitLeft,visitLeft,root,root] at f
  exact f.1

theorem second (h : Aligned R m c a) : R (right c) (right a) := by
  have f := h _ _ (Place.second m) _ _ rfl rfl
  rw [visitRight,visitRight,root,root] at f
  exact f.1

theorem descendLeft (h : Aligned R (S m) c a) : Aligned R m (left c) (left a) := by
  intro n p g x y f k
  exact h _ _ g.left _ _ ((visitLeft ..).trans f) ((visitLeft ..).trans k)

theorem descendRight (h : Aligned R (S m) c a) : Aligned R m (right c) (right a) := by
  intro n p g x y f k
  exact h _ _ g.right _ _ ((visitRight ..).trans f) ((visitRight ..).trans k)

end Aligned

#print axioms aligned
#print axioms bijective
#print axioms Aligned.descendRight
end LTF.TOP3.Command.Syntax
