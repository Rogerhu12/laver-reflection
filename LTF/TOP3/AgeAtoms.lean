import LTF.TOP3.AgeBase
import LTF.TOP3.AgeDeny
import LTF.TOP3.RelativeAgreement

/-! At upper endpoint k the equality test uses observation k+1.
Membership compares a representative at k. Both survive movement
to a smaller endpoint, even when the names have higher grades. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

namespace Scale
open Age
variable {K : M} (J : Scale L R A (S K))

theorem incLe {a b : M} (q : le a b) : le (S a) (S b) :=
  lt_succ.mp (succ_lt_succ (lt_succ.mpr q))

theorem under (v : Counter K) : le v.val (S K) :=
  le_trans v.property (le_of_lt (lt_succ_self _))

def equals : Panel L (duo P) (bottom K) (spanSize (S K)) where
  width v := spanSize (S v.val)
  within v := spanLe (incLe v.property)
  read v := J.level (S v.val)
  lower := by
    intro v u w le' yes
    change le u.val v.val at le'
    obtain ⟨j,a,b⟩ := w.src
    have q := incLe v.property
    exact J.restrict q (incLe le') ⟨_,j,w.bound,a,b,w.front.bound (J.low q)⟩
      w.valid.1 w.valid.2 yes

def belongs : Panel L (duo P) (bottom K) (spanSize (S K)) where
  width v := spanSize v.val
  within v := spanLe (under v)
  read v := J.mem v.val
  lower := by
    intro v u w le' yes
    change le u.val v.val at le'
    obtain ⟨j,a,b⟩ := w.src
    exact J.restrictMem (under v) le' ⟨_,j,w.bound,a,b,w.front.bound (J.low (under v))⟩
      w.valid.1 w.valid.2 yes

abbrev affirm (J : Scale L R A (S K))
    (B : Panel L (duo P) (bottom K) (spanSize (S K))) :=
  (B.above (orderBase K)).test (order (orderBase K)) (le_of_lt J.high)

abbrev oppose (J : Scale L R A (S K))
    (B : Panel L (duo P) (bottom K) (spanSize (S K))) :=
  (B.negative (orderBase K)).test (order (orderBase K)) (succ_le_of_lt J.high)

theorem rejectEq : Reject (J.affirm J.equals) (J.oppose J.equals) :=
  (J.equals.opposed (orderBase K) J.high).reject

theorem rejectMem : Reject (J.affirm J.belongs) (J.oppose J.belongs) :=
  (J.belongs.opposed (orderBase K) J.high).reject

theorem oppose_iff (B : Panel L (duo P) (bottom K) (spanSize (S K)))
    (w : Joint L (duo P) (dial K)) :
    J.oppose B w ↔ ∀ y : Counter K, le y.val w.2.base.val → le w.2.bound y.val →
      (B.read y).deny.holds w.1.arg w.1.col :=
  ⟨fun no y a b => no y a ((roomBottom _).mpr b),
    fun no y a b => no y a ((roomBottom _).mp b)⟩

#print axioms rejectEq
#print axioms rejectMem
end Scale
end LTF.TOP3.Command.Relative
