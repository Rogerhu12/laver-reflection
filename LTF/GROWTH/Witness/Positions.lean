import LTF.TOPJOIN.Plan

/-! Positions for the input, the simultaneous cutoff, and the
minimum request for an arbitrary label. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {m n : M}

def pick (j : M) := pair (num 10) j
def Precedes (m n : M) := (m = num 0 ∧ n = num 0) ∨ n = S m

theorem Precedes.low (e : Precedes m n) : le m n := by
  rcases e with ⟨rfl,rfl⟩|rfl
  · exact le_refl _
  exact le_of_lt (lt_succ_self _)

theorem prev (n : M) : ∃ m, Precedes m n := by
  rcases zero_or_succ n with rfl|⟨m,rfl⟩
  · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
  exact ⟨m,.inr rfl⟩

def source : M := pick (num 0)
def limit : M := pick (num 1)

#print axioms prev
end LTF.GROWTH.Witness
