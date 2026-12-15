import LTF.TOP2.BranchCodes

/-!
# Fresh slots for the next universal challenge

All names read by the command at address a are strictly below a.
An earlier universal may also use a name larger than a, but it can
only be the counter of that earlier address. Injectivity deals with
this second case. Neither argument refers to an external bound on a.
-/
namespace LTF.TOP2.Branch.Raw
open LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (span above)
variable {M : Type} [Ops M] [IsPA M]

private theorem part {n : Nat} (v : Fin n → M) (i : Fin n) :
    lt (v i) (SourcePA.block v) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [SourcePA.block]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fst_lt_pair ..
    · exact lt_trans (ih (fun j => v j.succ) j) (snd_lt_pair ..)

private theorem operand (tag : Nat) (x y z : M) (e : z = x ∨ z = y) :
    lt z (atom tag x y) := by
  rcases e with rfl|rfl
  · exact lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
  · exact lt_trans (snd_lt_pair ..) (snd_lt_pair ..)

theorem slotBelow (p : Fm) (θ : Nat → M) (i : Nat) (hi : i < span p) :
    lt (θ i) (atom 2 (num p.code)
      (SourcePA.block (fun j : Fin (span p) => θ j.val))) :=
  lt_trans (part (fun j : Fin (span p) => θ j.val) ⟨i,hi⟩)
    (lt_trans (snd_lt_pair ..) (snd_lt_pair ..))

theorem below (p : Fm) (θ : Nat → M) (i : Nat) (hi : p.free i = true) :
    lt (θ i) (address p θ) := by
  have j : i < span p := by
    apply Nat.lt_of_not_ge
    intro h
    rw [above h] at hi
    contradiction
  cases p with
  | eq x y | mem x y =>
    simp only [Fm.free,Bool.or_eq_true,beq_iff_eq] at hi
    rw [address]
    exact operand _ _ _ _ (hi.imp (congrArg θ) (congrArg θ))
  | neg p => exact slotBelow (.neg p) θ i j
  | imp p q => exact slotBelow (.imp p q) θ i j
  | all x p => exact slotBelow (.all x p) θ i j

theorem counterAbove (a : M) : lt a (counter a) := snd_lt_pair ..

theorem fresh {a : M} {p : Fm} {θ : Nat → M} (h : lt (address p θ) a)
    (i : Nat) (hi : p.free i = true) : name (θ i) ≠ name (counter a) := by
  intro e
  have low := lt_trans (below p θ i hi) (lt_trans h (counterAbove a))
  rw [nameInj e] at low
  exact lt_irrefl _ low

theorem freshBody {a : M} {x : Nat} {p : Fm} {θ : Nat → M}
    (h : lt (address (.all x p) θ) a) (i : Nat) (hi : p.free i = true) :
    name (setAt θ x (counter (address (.all x p) θ)) i) ≠ name (counter a) := by
  by_cases e : i = x
  · rw [setAt,if_pos e]
    intro eq
    have same := (pair_inj (nameInj eq)).2
    rw [same] at h
    exact lt_irrefl _ h
  · rw [setAt,if_neg e]
    exact fresh h i (by simp [Fm.free,e,hi])

#print axioms below
#print axioms fresh
#print axioms freshBody
end LTF.TOP2.Branch.Raw
