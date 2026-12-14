import LTF.RULES.RawFree
import LTF.RULES.RawSubst

/-! Exact positive free-name tests and constructive absence rules for
the original internal program. -/
namespace LTF.RULES.RawTree
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun RawAccess
open LTF.LA2.Checker (Absent)
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
variable {M : Type} [Ops M] [IsPA M] {x i j : M}

private theorem freeAtomicOut (k : Nat) (kind : k = 0 ∨ k = 1)
    (h : Runs B.Raw.free (pair x (atom k i j)) (num 1)) : x = i ∨ x = j := by
  obtain ⟨a,b,u,v,_,_,_,_,run⟩ := (freeGraph h).node (atomNe k i j)
  have rn := frameNode x (atom k i j) u v
  have ri := RawFold.leftFrom rn (atomLeft k i j)
  have rj := RawFold.rightFrom rn (atomRight k i j)
  have rx := frameParameter x (atom k i j) u v
  have tests : Runs (either (same B.Raw.A.id.hd (left nodeP))
      (same B.Raw.A.id.hd (right nodeP))) (frame x (atom k i j) u v) (num 1) := by
    rcases kind with rfl | rfl
    · exact mux0 (head rn) run
    · exact mux1 (head rn) run
  rcases runEither tests with hit | hit
  · obtain ⟨z,hx,hi⟩ := runEq hit
    exact .inl ((RawRun.unique hx rx).symm.trans (RawRun.unique hi ri))
  · obtain ⟨z,hx,hj⟩ := runEq hit
    exact .inr ((RawRun.unique hx rx).symm.trans (RawRun.unique hj rj))

theorem freeEqIff :
    Runs B.Raw.free (pair x (atom 0 i j)) (num 1) ↔ x = i ∨ x = j := by
  constructor
  · exact freeAtomicOut 0 (.inl rfl)
  · intro casesAt
    rcases casesAt with eq | eq
    · subst i
      exact freeEqLeft x j
    · subst j
      exact freeEqRight x i

theorem freeMemIff :
    Runs B.Raw.free (pair x (atom 1 i j)) (num 1) ↔ x = i ∨ x = j := by
  constructor
  · exact freeAtomicOut 1 (.inr rfl)
  · intro casesAt
    rcases casesAt with eq | eq
    · subst i
      exact freeMemLeft x j
    · subst j
      exact freeMemRight x i

theorem freeNegIff :
    Runs B.Raw.free (pair x (negCode i)) (num 1) ↔
      Runs B.Raw.free (pair x i) (num 1) := by
  refine ⟨?_,freeNeg⟩
  intro h
  obtain ⟨a,b,u,v,ha,_,ga,_,run⟩ := (freeGraph h).node (negNe i)
  rw [RawRun.unique ha (negLeft i)] at ga
  have rn := frameNode x (negCode i) u v
  have child := mux2 (head rn) run
  rw [RawRun.unique (frameFirst x (negCode i) u v) child] at ga
  exact freeRun ga

theorem freeImpIff :
    Runs B.Raw.free (pair x (atom 3 i j)) (num 1) ↔
      Runs B.Raw.free (pair x i) (num 1) ∨ Runs B.Raw.free (pair x j) (num 1) := by
  constructor
  · intro h
    obtain ⟨a,b,u,v,ha,hb,ga,gb,run⟩ := (freeGraph h).node (atomNe 3 i j)
    rw [RawRun.unique ha (atomLeft 3 i j)] at ga
    rw [RawRun.unique hb (atomRight 3 i j)] at gb
    have rn := frameNode x (atom 3 i j) u v
    rcases runEither (mux3 (head rn) run) with left | right
    · rw [RawRun.unique (frameFirst x (atom 3 i j) u v) left] at ga
      exact .inl (freeRun ga)
    · rw [RawRun.unique (frameSecond x (atom 3 i j) u v) right] at gb
      exact .inr (freeRun gb)
  · exact fun h => h.elim freeImpLeft freeImpRight

theorem freeAllIff :
    Runs B.Raw.free (pair x (atom 4 i j)) (num 1) ↔
      i ≠ x ∧ Runs B.Raw.free (pair x j) (num 1) := by
  constructor
  · intro h
    obtain ⟨a,b,u,v,_,hb,_,gb,run⟩ := (freeGraph h).node (atomNe 4 i j)
    rw [RawRun.unique hb (atomRight 4 i j)] at gb
    have rn := frameNode x (atom 4 i j) u v
    have ri := RawFold.leftFrom rn (atomLeft 4 i j)
    have rx := frameParameter x (atom 4 i j) u v
    obtain ⟨different,child⟩ := runBoth (mux4 (head rn) run)
    rw [RawRun.unique (frameSecond x (atom 4 i j) u v) child] at gb
    rcases branch rx ri different with ⟨_,bad⟩ | ⟨ne,_⟩
    · exact (oneNe (runLit bad)).elim
    · exact ⟨Ne.symm ne,freeRun gb⟩
  · exact fun h => freeAll h.1 h.2

theorem absentEqIntro (hi : x ≠ i) (hj : x ≠ j) : Absent x (atom 0 i j) :=
  absentOfNotFree (fun h => (freeEqIff.mp h).elim hi hj)

theorem absentMemIntro (hi : x ≠ i) (hj : x ≠ j) : Absent x (atom 1 i j) :=
  absentOfNotFree (fun h => (freeMemIff.mp h).elim hi hj)

theorem absentNegIntro (h : Absent x i) : Absent x (negCode i) :=
  absentOfNotFree (fun f => absentNotFree h (freeNegIff.mp f))

theorem absentImpIntro (h : Absent x i) (g : Absent x j) : Absent x (atom 3 i j) :=
  absentOfNotFree (fun f => (freeImpIff.mp f).elim (absentNotFree h) (absentNotFree g))

theorem absentAllIntro (i : M) (h : Absent x j) : Absent x (atom 4 i j) :=
  absentOfNotFree (fun f => absentNotFree h (freeAllIff.mp f).2)

theorem absentAllBound (x j : M) : Absent x (atom 4 x j) :=
  absentOfNotFree (fun f => (freeAllIff.mp f).1 rfl)

theorem absentAllIff : Absent x (atom 4 i j) ↔ i = x ∨ Absent x j := by
  constructor
  · intro h
    by_cases eq : i = x
    · exact .inl eq
    · exact .inr (absentAll eq h)
  · intro casesAt
    rcases casesAt with eq | h
    · subst i
      exact absentAllBound x j
    · exact absentAllIntro i h

#print axioms freeEqIff
#print axioms freeNegIff
#print axioms freeImpIff
#print axioms freeAllIff
#print axioms absentAllBound
end LTF.RULES.RawTree
