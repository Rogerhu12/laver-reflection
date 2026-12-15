import LTF.GROWTH.Small.Lambda

/-! The critical sequence which will be shared by all the long rows.
The last three extra points are reserved for the doubling argument. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

abbrev tip (r : M) := S (S (S r))

structure Spine (r K : M) (A : M → M) : Prop where
  dag : Definable₂ (fun i x => A i = x)
  zero : A (num 0) = num 0
  small : lt K (P s)
  inc : ∀ {i j}, lt i j → le j (tip r) → lt (A i) (A j)
  live : lt (A (tip r)) s
  next : ∀ i, lt i (tip r) → J C K (A i) = A (S i)

variable {C} {A : M → M} {K : M}

theorem Spine.base (g : Spine C r K A) : lt (num 0) s := lt_of_le_of_lt (zero_le _) g.live

theorem Spine.mono (g : Spine C r K A) (a : le i j) (b : le j (tip r)) : le (A i) (A j) := by
  rcases a with p|rfl
  · exact le_of_lt (g.inc p b)
  exact le_refl _

theorem Spine.low (g : Spine C r K A) (p : le i (tip r)) : lt (A i) s :=
  lt_of_le_of_lt (g.mono p (le_refl _)) g.live

theorem belowTip (r : M) : lt r (tip r) :=
  lt_trans (lt_succ_self _) (lt_trans (lt_succ_self _) (lt_succ_self _))

theorem Spine.bound (g : Spine C r K A) (p : le i r) : lt (A i) s :=
  g.low (le_trans p (le_of_lt (belowTip _)))

theorem Spine.notZero (g : Spine C r K A) : lt (num 0) K := by
  refine (zero_le _).resolve_right ?_
  intro e
  have v := g.next _ (zero_lt_succ _)
  have p := g.inc (lt_succ_self (num 0)) (succ_le_of_lt (zero_lt_succ _))
  rw [← e] at v
  have z : J C (num 0) (A (num 0)) = A (num 0) :=
    C.table.atZero (le_of_lt (g.bound (zero_le _)))
  rw [← v,z] at p
  exact lt_irrefl _ p

theorem Ladder.lastSmall {f : M → M} (a : Ladder (S i) f)
    (h : Least (S j) s) (p : le (f i) j) : lt (f (S i)) s := by
  have q : Least (S (f i)) (S (f (S i))) := a.step i (lt_succ_self _)
  rcases p with r|r
  · exact lt_trans (lt_succ_self _) (q.strict h (succ_lt_succ r))
  rw [r] at q
  rw [← q.unique h]
  exact lt_succ_self _

theorem Ladder.before {f : M → M} (a : Ladder (S i) f) : Ladder i f :=
  ⟨a.graph,a.zero,fun j h => a.step j (lt_trans h (lt_succ_self _))⟩

#print axioms Spine.notZero
end LTF.GROWTH.Small
