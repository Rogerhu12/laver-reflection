import LTF.RULES.RankTailMinimalMask
import LTF.RULES.RankTailReachDegree

/-! A numerically minimal actual mask is already closed under the
dependency pruning from its original seed.  The proof uses inclusion
of every arithmetic bit, not only the formula-assignment marks.
Consequently the original, unchanged minimal mask inherits the
seed's degree bound. -/
namespace LTF.RULES.RankTail.Dependency
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]

/-- The comprehension exposes its full bit inclusion, including
indices which do not encode source points. -/
theorem clipSubset (p reached : M) :
    ∃ out, Cut p reached out ∧ MinimalMask.Subset out p := by
  let Q := fun point : M =>
    ∃ c e, point = pair c e ∧ mark p c e ∧ Keep reached c e
  have defined : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_mark (dt_const p) (dt_var 1) (dt_var 0))
        (app₂ (keepDefined reached) (dt_var 1) (dt_var 0)))
  obtain ⟨out,_,matching⟩ := Coded.boundedCode defined p (by
    rintro point ⟨c,e,rfl,hit,_⟩
    exact Names.bit_lt hit)
  refine ⟨out,?_,?_⟩
  · intro c e
    change bit out (pair c e) ↔ _
    rw [matching]
    constructor
    · rintro ⟨a,d,equal,hit,selected⟩
      have ca : c = a := (pair_inj equal).1
      have ed : e = d := (pair_inj equal).2
      exact ⟨ca.symm ▸ ed.symm ▸ hit,ca.symm ▸ ed.symm ▸ selected⟩
    · rintro ⟨hit,selected⟩
      exact ⟨c,e,rfl,hit,selected⟩
  · intro index hit
    obtain ⟨c,e,equal,original,_⟩ := (matching index).mp hit
    exact equal.symm ▸ original

end LTF.RULES.RankTail.Dependency

namespace LTF.RULES.RankTail.MinimalMask
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h b seedP seedS oldP oldS p s i body e degree bound : M}

/-- No table, challenge, source projection, or signed support is
changed in this conclusion: leastness forces both actual pruning
outputs to equal the original minimal codes. -/
theorem Minimal.pruned
    (minimal : Minimal h b seedP seedS oldP oldS p s) :
    Dependency.Pruned h b p s seedP seedS p s := by
  obtain ⟨seed,roots⟩ := Join.combine seedP seedS
  obtain ⟨reached,code,_⟩ := Dependency.construct h b p s seed
  obtain ⟨u,left,leftSubset⟩ := Dependency.clipSubset p reached
  obtain ⟨v,right,rightSubset⟩ := Dependency.clipSubset s reached
  have candidate : Candidate h b seedP seedS oldP oldS u v :=
    ⟨Dependency.mask minimal.mask code left right,
      Dependency.preservesSeed roots code minimal.seed left right,
      fun index hit => minimal.1.2.2.1 index (leftSubset index hit),
      fun index hit => minimal.1.2.2.2 index (rightSubset index hit)⟩
  have leftLe : le u p := BitOrder.subset leftSubset
  have rightLe : le v s := BitOrder.subset rightSubset
  have leftEq : u = p := le_antisymm leftLe (le_of_not_lt (by
    intro smaller
    exact minimal.2 u v candidate (lt_of_le_of_lt
      (add_le_add_left rightLe u) (add_lt_add_right smaller s))))
  have rightEq : v = s := le_antisymm rightLe (le_of_not_lt (by
    intro smaller
    exact minimal.2 u v candidate (lt_of_le_of_lt
      (add_le_add_right leftLe v) (add_lt_add_left smaller p))))
  subst u
  subst v
  exact ⟨seed,reached,roots,code,left,right⟩

theorem Minimal.universalReach
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (hit : mark p (atom 4 i body) e ∨ mark s (atom 4 i body) e) :
    ∃ seed reached, Dependency.Roots seedP seedS seed ∧
      Dependency.Codes h b p s seed reached ∧
      bit reached (pair (atom 4 i body) e) := by
  obtain ⟨seed,reached,roots,code,left,right⟩ := minimal.pruned
  have selected : Dependency.Keep reached (atom 4 i body) e :=
    hit.elim left.member right.member
  exact ⟨seed,reached,roots,code,selected.universal⟩

theorem Minimal.universalDegree
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound)
    (hit : mark p (atom 4 i body) e ∨ mark s (atom 4 i body) e)
    (rank : KeyDegree.Degree (atom 4 i body) degree) : le degree bound :=
  Dependency.Pruned.universalDegree minimal.pruned largest hit rank

#print axioms Minimal.pruned
#print axioms Minimal.universalReach
#print axioms Minimal.universalDegree
end LTF.RULES.RankTail.MinimalMask
