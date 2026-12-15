import LTF.TOP3.AgeCodes
import LTF.TOP3.AgeReplace

/-! A guard starting at three remains large enough to read
ordered graphs on numerals. The first extension needs fewer than
2^(n+3) countdown positions. A proof of size d and its original
323 extra positions pay for the observation widths as soon as
2^(n+4) is at most d+256. -/
namespace LTF.TOP3.Command.Age
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X W : Type} [Ops M] [IsPA M] {s t h H l n r m j K : M}
  {T : Table s t} {P : Slots T h X} {L : Series T h H l} {F : Frame M W}

open Relative (spanSize)

def load (n : M) := pow (num 2) (S (S (S n)))

theorem growth (n : M) : S (advance n (num 3)) = pow (num 2) (S (S n)) := by
  have a : add (num 2 : M) n = S (S n) := by
    rw [numeral 1,numeral 0,succ_add,succ_add,zero_add]
  rw [clock,← numeral 3,← a,pow_add,← num_pow] <;> rfl

theorem needed (n : M) : lt (reserve n (num 3)) (load n) := by
  rw [load,two_pow_succ,← growth]
  have a : lt (ticks n (num 3)) (S (advance n (num 3))) :=
    lt_succ.mpr (le_add_left ..)
  exact lt_trans (add_lt_add_right a _) (add_lt_add_left (lt_succ_self _) _)

theorem low (n : M) : le (num 3) (load n) :=
  le_trans (le_add_right (num 3) (ticks n (num 3)))
    (le_trans (le_add_left (ticks n (num 3)) (advance n (num 3))) (le_of_lt (needed n)))

def beginAt (n : M) : Dial (load n) := initial _ _ (low n)

theorem since {w z : Dial K} (e : (dial K).Move w z) :
    le w.bound z.base.val := le_trans e.2 (bound_le z)

theorem runAt (n : M) : ∃ z, (dial (load n)).Step n (beginAt n) z :=
  firstRun (low n) (le_of_lt (needed n))

def paid (n d : M) := le (pow (num 2) (S (S (S (S n))))) (add d (num 256))

theorem fit {d : M} (p : paid n d) : lt (spanSize (S (load n))) (add d (num 323)) := by
  have bound : le (add (load n) (load n)) (add d (num 256)) := by
    unfold paid at p
    rw [two_pow_succ] at p
    exact p
  have eq (x : M) : spanSize (S x) = add (add x x) (num 3) := by
    rw [Relative.spanSucc,spanSize,numeral 2,numeral 1,numeral 0,
      add_succ,add_succ,add_succ,add_zero]
  rw [eq]
  refine lt_of_le_of_lt (add_le_add_right bound (num 3)) ?_
  rw [add_assoc,← num_add]
  exact add_lt_add_left (num_lt.mpr (by decide)) _

theorem four (d : M) : paid (num 4) d := by
  have q : (pow (num 2) (S (S (S (S (num 4))))) : M) = num 256 := by
    rw [← numeral 4,← numeral 5,← numeral 6,← numeral 7,← num_pow] <;> rfl
  unfold paid
  rw [q]
  exact le_add_left ..

#print axioms runAt
#print axioms fit
#print axioms four
end LTF.TOP3.Command.Age
