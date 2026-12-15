import LTF.RULES.KeyPaddingBatch

/-! Padding preserves the all-level part of the actual selector.
The numerical selector bound is a separate explicit obligation;
no monotonicity of least assignment updates is assumed. -/
namespace LTF.RULES.SelectorTransport
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Assignment (Change Admissible)
open Choice (chart)
open Tower (names selector cap lim)
variable {M : Type} [Ops M] [IsPA M]
variable {e f g v j i z x a b c p q : M}

theorem successorMono {x y : M} (order : le x y) : le (S x) (S y) := by
  rcases order with below | rfl
  · exact .inl (succ_lt_succ below)
  · exact le_refl _

theorem pairMono {x y a b : M} (first : le x a) (second : le y b) :
    le (pair x y) (pair a b) := by
  unfold pair
  exact le_trans
    (mul_le_mul_right (pow_le_pow_two first) (S (mul (num 2) y)))
    (mul_le_mul_left (successorMono (mul_le_mul_left second (num 2)))
      (pow (num 2) a))

theorem capMono {x y : M} (order : le x y) : le (cap x) (cap y) :=
  pairMono (successorMono (mul_le_mul_left (pow_le_pow_two order) (num 2)))
    (successorMono (successorMono order))

theorem limMono {x y : M} (order : le x y) : le (lim x) (lim y) :=
  capMono (capMono order)

/-- An internal coordinate at or beyond the whole code is missing,
even when the list has nonstandard length. -/
theorem lookupAbove (room : le e j) : Lookup e j (num 1) := by
  have missing : ¬ ∃ x, Gets e j x := by
    rintro ⟨x,t,_,drop⟩
    have small : lt j e :=
      lt_of_lt_of_le (lt_add_of_pos_right j (pair_pos x t)) (drops_budget drop)
    exact not_lt_of_le room small
  exact fun _ => ⟨missing,rfl⟩

theorem reflectDefault {D : M → Prop}
    (one : D (num 1)) (original : Lookup e j (num 1))
    (padding : Change e j z f) (target : Admissible D f) : Admissible D e := by
  intro k y read
  by_cases atSlot : k = j
  · subst k
    rw [Diagonal.unique read original]
    exact one
  · exact target k y (padding.2 k atSlot y read)

theorem levels (room : le e j) (padding : Change e j z f) :
    ∀ h, Admissible (names h) f → Admissible (names h) e :=
  fun h target => reflectDefault (Assignment.defaultDomain h) (lookupAbove room)
    padding target

/-- Simultaneous updates elsewhere retain both the padding change
and the original default at its coordinate. This uses the actual
lookup relation, without identifying update codes. -/
theorem afterUpdates (different : i ≠ j)
    (original : Lookup e j (num 1)) (padding : Change e j z f)
    (left : Change e i x g) (right : Change f i x v) :
    Lookup g j (num 1) ∧ Change g j z v := by
  refine ⟨left.2 j (Ne.symm different) (num 1) original,?_,?_⟩
  · exact right.2 j (Ne.symm different) z padding.1
  · intro k yDifferent y read
    by_cases updated : k = i
    · subst k
      rw [Diagonal.unique read left.1]
      exact right.1
    · have old : Lookup e k y := (SubstitutionEnv.away left updated).mp read
      exact right.2 k updated y (padding.2 k yDifferent y old)

theorem levelsAfter (different : i ≠ j)
    (original : Lookup e j (num 1)) (padding : Change e j z f)
    (left : Change e i x g) (right : Change f i x v) :
    ∀ h, Admissible (names h) v → Admissible (names h) g := by
  obtain ⟨default,change⟩ := afterUpdates different original padding left right
  exact fun h target => reflectDefault (Assignment.defaultDomain h) default change target

/-- Exactly the two conditions consumed by the unmodified selector:
the numerical budget and reflection of admitted levels. -/
theorem selectorMove {oldBinder newBinder witness : M}
    (budget : le (add e a) (add f b))
    (reflect : ∀ h, Admissible (names h) f → Admissible (names h) e)
    (source : chart selector oldBinder a e witness) :
    chart selector newBinder b f witness := by
  obtain ⟨small,typed⟩ := (Tower.eligible oldBinder a e witness).mp source
  exact (Tower.eligible newBinder b f witness).mpr
    ⟨lt_of_lt_of_le small (limMono (successorMono (successorMono budget))),
      fun h target => typed h (reflect h target)⟩

theorem paddedSelector {oldBinder newBinder witness : M}
    (room : le e j) (padding : Change e j z f)
    (budget : le (add e a) (add f b))
    (source : chart selector oldBinder a e witness) :
    chart selector newBinder b f witness :=
  selectorMove budget (levels room padding) source

theorem updatedSelector {oldBinder newBinder witness : M}
    (different : i ≠ j) (room : le e j) (padding : Change e j z f)
    (left : Change e i x g) (right : Change f i x v)
    (budget : le (add g a) (add v b))
    (source : chart selector oldBinder a g witness) :
    chart selector newBinder b v witness :=
  selectorMove budget (levelsAfter different (lookupAbove room) padding left right) source

/-- The exact source entry of a batch image also reflects every
admissible level. Its source environment bound comes from the mark. -/
theorem imageReflects {F : M → M → Prop}
    (image : KeyPadding.Image F p j z q) (room : le p j) (hit : mark q c f) :
    ∃ e, mark p c e ∧ F c e ∧ Choice.Next e j z f ∧
      ∀ h, Admissible (names h) f → Admissible (names h) e := by
  obtain ⟨e,old,typed,next⟩ := (image c f).mp hit
  have small : lt e p := lt_trans (snd_lt_pair c e) (Names.bit_lt old)
  exact ⟨e,old,typed,next,levels (le_trans (.inl small) room) next.1⟩

#print axioms lookupAbove
#print axioms afterUpdates
#print axioms selectorMove
#print axioms updatedSelector
#print axioms imageReflects
end LTF.RULES.SelectorTransport
