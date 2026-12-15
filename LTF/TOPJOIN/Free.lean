import LTF.TOPJOIN.Reservation
import LTF.TOPJOIN.Plan

/-! A price protects its own slot, all smaller slots and its three
hidden graph coordinates from subsequent updates. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z e c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}

def Pending (i x : M) := (∃ j, lt i j ∧ AnySlot j x) ∨ AuxSlot i x ∨ x = fresh i

theorem Pending.high (a : Pending i x) : lt i x := by
  rcases a with ⟨j,m,t⟩ | (rfl|rfl|rfl|rfl) | rfl
  · exact lt_of_lt_of_le m t.free.1
  all_goals first | exact snd_lt_pair .. | exact freshAbove _

theorem Pending.low (a : Pending i x) (l : le j i) : j ≠ x := by
  intro e
  exact lt_irrefl _ (lt_of_le_of_lt l (by rw [← e] at a; exact a.high))

theorem differentTag {m n : Nat} (p : m ≠ n) (a b : M) :
    pair (num m) a ≠ pair (num n) b :=
  fun e => p (num_inj.mp (pair_inj e).1)

theorem Pending.hidden (a : Pending i x) {m : Nat} (l : 7 ≤ m) (u : m ≤ 9) :
    pair (num m) i ≠ x := by
  have h {n : Nat} {j : M} (r : lt i j) : pair (num m) i ≠ pair (num n) j := by
    intro e
    exact lt_irrefl _ ((pair_inj e).2 ▸ r : lt j j)
  rcases a with ⟨j,r,((⟨rfl,y,rfl|rfl⟩|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)|rfl)⟩ |
    (rfl|rfl|rfl|rfl) | rfl
  all_goals first
    | exact h r
    | exact differentTag (by omega) _ _
    | exact (freshNe (by omega : m ≠ 0) _ _).symm

theorem Pending.aux (t : AuxSlot i x) : Pending i x := .inr (.inl t)

theorem Pending.fresh (i : M) : Pending i (LTF.DESCENT.Trial.fresh i) :=
  .inr (.inr rfl)

theorem Pending.later (h : lt i j) (t : AnySlot j x) : Pending i x :=
  .inl ⟨j,h,t⟩

#print axioms Pending.hidden
end LTF.TOPJOIN
