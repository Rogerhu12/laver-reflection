import LTF.B.FromTape.WitnessNormalIndex

/-! The exact index environments below a consecutive block of binders. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LTF.B.FromTape.Body.Witness.Index (atBinder)

def under (n : Nat) (σ : Nat → Nat) : Nat → (Nat → Nat)
  | 0 => σ
  | k+1 => atBinder (n+k) (under n σ k)

theorem oldAt {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) (k : Nat) :
    under n σ k a = under m τ k b := by
  induction k with
  | zero => exact same
  | succ k ih =>
    exact oldName (by omega : a < n+k) (by omega : b < m+k) ih

theorem freshAt (n m : Nat) (σ τ : Nat → Nat) (k : Nat) :
    ∀ i, i < k → under n σ k (n+i) = under m τ k (m+i) := by
  induction k with
  | zero =>
    intro i hi
    omega
  | succ k ih =>
    intro i hi
    by_cases last : i = k
    · subst i
      exact newName (n+k) (m+k) (under n σ k) (under m τ k)
    · have earlier : i < k := by omega
      exact oldName (by omega : n+i < n+k) (by omega : m+i < m+k)
        (ih i earlier)

#print axioms oldAt
#print axioms freshAt
end LTF.B.FromTape.Body.Normal.Indexed
