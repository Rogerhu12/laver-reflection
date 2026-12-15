import LTF.TOPJOIN.Neighbor

/-! The name of a Tarski witness determines both the cut and the
whole previous question. Every old parameter test has smaller price. -/
namespace LTF.TOPJOIN.Near
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup existsLookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {e' : M}

def price (z i q e : M) := witness z (pair (quant i q) e) e

theorem queryLow (z i q e : M) : lt (pair (quant i q) e) (price z i q e) :=
  (witnessHigh z _ e).1

theorem memLow (z i q e : M) : lt (address 1 (S e) z) (price z i q e) :=
  (witnessHigh z _ e).2

theorem rightLow (z i q e : M) : lt z (price z i q e) :=
  lt_trans addressRight (memLow z i q e)

theorem aboveOne (z i q e : M) : lt (num 1) (price z i q e) :=
  lt_trans (num_lt.mpr (by decide : 1 < 5)) (fst_lt_pair ..)

theorem oldFits (z i q e : M) : Fits e (price z i q e) :=
  fun _ _ look => lt_trans addressLeft (witnessParam z (pair (quant i q) e) look)

theorem priceOnly {z' i' q' : M}
    (r : price z i q e = price z' i' q' e') :
    z = z' ∧ i = i' ∧ q = q' ∧ e = e' := by
  have t := pair_inj (pair_inj r).2
  have u := pair_inj (pair_inj t.2).1
  have a := pair_inj (pair_inj u.1).2
  exact ⟨t.1,a.1,(pair_inj a.2).1,u.2⟩

def entry (x y : M) := pair x (pair y (num 0))
def token : M := LTF.H6.Diagonal.atom 1 (num 0) (num 1)

theorem tokenLow (r : lt (price z i q e) k) (room : le (fresh k) d) :
    lt (token (M := M)) d :=
  lowCode (lt_trans (memLow z i q e) r) room

theorem entryFits (one : lt (num 1) a) (u : lt x a) (v : lt y a) :
    Fits (entry x y) a := by
  intro j t g
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · rwa [H6.Diagonal.unique g (slotZero x y)]
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · rw [← numeral 0] at g
    rwa [H6.Diagonal.unique g (slotOne x y)]
  unfold entry at g
  rw [H6.Assignment.tail,H6.Assignment.tail] at g
  rwa [H6.Diagonal.unique g (H6.Assignment.nilValue j)]

theorem cheap (r : lt a k) (room : le (fresh k) d) : lt a d :=
  lt_trans (freshAbove _) (lt_of_lt_of_le (freshIncreases r) room)

#print axioms priceOnly
#print axioms entryFits
end LTF.TOPJOIN.Near
