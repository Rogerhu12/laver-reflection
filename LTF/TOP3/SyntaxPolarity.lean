import LTF.TOP3.SyntaxBand

/-! Arithmetic budgets for the two readings of the actual constructors.
Only the positive universal reading spends one additional coordinate.
The final bound applies at once to every checked segment. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.LA2.Checker LTF.I.References
variable {M : Type} [Ops M] [IsPA M] {a b c i n q d t : M}

private theorem flipUp (h : lt c (tower (add n n))) : le (S (neg c)) n := by
  rcases zero_or_succ n with rfl|⟨m,rfl⟩
  · rw [add_zero,start] at h
    exact (not_lt_zero _ h).elim
  rw [succ_add,add_succ] at h
  exact Wire.succMono (negLow h)

theorem flipCost (a : M) :
    le (neg a) (pos (opposite a)) ∧ le (pos a) (neg (opposite a)) := by
  have h := flipUp (smallerNeg (posBound (opposite a)))
  exact ⟨le_trans (le_of_lt (lt_succ_self _)) h,
    posLow (smallerNeg (negBound (opposite a)))⟩

theorem implicationCost (a b : M) :
    (le (neg a) (pos (arrow a b)) ∧ le (pos b) (pos (arrow a b))) ∧
    (le (pos a) (neg (arrow a b)) ∧ le (neg b) (neg (arrow a b))) := by
  obtain ⟨u,v⟩ := smallerArrow (posBound (arrow a b))
  obtain ⟨l,r⟩ := smallerArrow (negBound (arrow a b))
  exact ⟨⟨le_trans (le_of_lt (lt_succ_self _)) (flipUp u),
    posLow (lt_trans v (higher _))⟩,posLow l,le_trans (negPos b) (posLow r)⟩

theorem universalCost (i a : M) :
    le (S (neg a)) (pos (quant i a)) ∧ le (neg a) (neg (quant i a)) :=
  ⟨flipUp (smallerAll (posBound (quant i a))),
    le_trans (negPos a) (posLow (smallerAll (negBound (quant i a))))⟩

private theorem indexTwo (r : M) :
    index (num 2) r = S (S (S (add r r))) := by
  rw [index,numeral 1,numeral 0,succ_add,succ_add,zero_add]

theorem peakBound (d : M) :
    lt d (tower (S (S (S (add (peak d) (peak d)))))) := by
  have h := bound (num 2) d
  rw [indexTwo] at h
  exact h

theorem peakLow (ok : Checked d q) :
    le (tower (S (add (peak d) (peak d)))) d := by
  by_cases h : lt d (tower (S (add (peak d) (peak d))))
  · rcases zero_or_succ (peak d) with e|⟨m,e⟩
    · have low := checkedPrice ok
      rw [e,add_zero,rise,start,pow_zero,numeral 0] at h
      exact (not_lt_of_le (le_trans (succ_le_of_lt (two_pow_pos _)) low) h).elim
    have small : le (peak d) m := by
      apply minimize (k := num 2)
      rw [e,succ_add,add_succ] at h
      rwa [indexTwo]
    rw [e] at small
    exact (not_lt_of_le small (lt_succ_self _)).elim
  exact le_of_not_lt h

theorem segmentCosts (hit : Segment d t) (ok : Checked t q) :
    le (pos q) (peak d) ∧ le (neg q) (peak d) ∧
    le (S (S (depth q))) (width (add (peak d) (peak d))) := by
  obtain ⟨a,b⟩ := segmentCode (peakBound d) hit ok
  exact ⟨posLow a,le_trans (negPos q) (posLow a),b⟩

#print axioms implicationCost
#print axioms universalCost
#print axioms peakLow
#print axioms segmentCosts
end LTF.TOP3.Command.Syntax
