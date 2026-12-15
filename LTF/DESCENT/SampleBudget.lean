import LTF.DESCENT.Sample

/-! A common cutoff for both masks.  The sample uses all slots
below b, including questions about the separate omega slot. -/
namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.RULES.LongTrial
open LTF.H6.Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M] {b i j : M}

def rim (b : M) := pair b (pair Number.block Number.origin)

def budget (b : M) :=
  pair (pair (atom 0 (num 0) (num 1)) (atom 1 (num 0) (num 1)))
    (pair (rim b) (pair (rim b) (rim b)))

def Q (k : M) (V F : M → Prop) : Prop :=
  ∃ u, ∀ b, lt (budget b) k →
    Sample b (Trial.E V) (Trial.R V) (fun c e => F (pair c e)) u

theorem rimLow (b : M) : lt b (rim b) := fst_lt_pair ..

theorem budgetLow (b : M) : lt b (budget b) :=
  lt_trans (rimLow b) (lt_trans (fst_lt_pair ..) (snd_lt_pair ..))

theorem pairLow (hi : lt i b) (hj : lt j b) : lt (pair i j) (budget b) :=
  lt_trans (pair_lt_pair (lt_trans hi (rimLow b)) (lt_trans hj (rimLow b)))
    (lt_trans (snd_lt_pair ..) (snd_lt_pair ..))

private theorem addressLow {tag : Nat}
    (head : lt (atom tag (num 0) (num 1) : M)
      (pair (atom 0 (num 0) (num 1)) (atom 1 (num 0) (num 1))))
    (hi : lt i b) (hj : lt j (rim b)) : lt (Trial.address tag i j) (budget b) :=
  pair_lt_pair head (pair_lt_pair (lt_trans hi (rimLow b))
    (pair_lt_pair hj (lt_of_le_of_lt (zero_le _) (rimLow b))))

theorem eqLow (hi : lt i b) (hj : lt j b) : lt (Trial.address 0 i j) (budget b) :=
  addressLow (fst_lt_pair ..) hi (lt_trans hj (rimLow b))

theorem memLow (hi : lt i b) (hj : lt j b) : lt (Trial.address 1 i j) (budget b) :=
  addressLow (snd_lt_pair ..) hi (lt_trans hj (rimLow b))

theorem blockLow (hi : lt i b) : lt (Trial.address 1 i Number.block) (budget b) :=
  addressLow (snd_lt_pair ..) hi (lt_trans (fst_lt_pair ..) (snd_lt_pair ..))

end LTF.DESCENT.Readout
