import LTF.H6.Maps
import LTF.H6.Omega

/-! Decode the two rank clauses without choosing an index, a graph
or a model. The subset quantifier ranges over the full ambient type. -/
namespace LTF.H6.Rank
open LTF.B.ArithGraph LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds)
variable {α : Type} {r : α → α → Prop} {s : Nat → α} {m : Nat}

def SubsetOf (r : α → α → Prop) (x y : α) := ∀ z, r z x → r z y

def Rule (r : α → α → Prop) (H i A : α) :=
  ∀ x, r x A ↔ ∃ j B, r j i ∧ Entry r H j B ∧ SubsetOf r x B

def Stage (r : α → α → Prop) (a V : α) :=
  ∃ D H, B.IsSucc r a D ∧ FiniteGraph.FunctionOn r H D ∧ Entry r H a V ∧
    ∀ i A, Entry r H i A → Rule r H i A

theorem subsetAt (x y : Fin m) :
    Holds r s (subset x y).body ↔ SubsetOf r (s x) (s y) := by
  change Holds r s (univ (arr (mem (fresh m) (u x)) (mem (fresh m) (u y)))).body ↔ _
  simp only [holds_univ,holds_arr,holds_mem,read_old,read_new,SubsetOf]

theorem ruleAt (H i A : Fin m) :
    Holds r s (rankRule H i A).body ↔ Rule r (s H) (s i) (s A) := by
  change Holds r s (univ (equivF (mem (fresh m) (u A))
    (existsF (existsF (conj (mem (u (fresh (m+1))) (u₃ i))
      (conj (entry (u₃ H) (u (fresh (m+1))) (fresh (m+2)))
        (subset (u₂ (fresh m)) (fresh (m+2))))))))).body ↔ _
  simp only [holds_univ,holds_equiv,holds_mem,holds_ex,holds_conj,holds_entry,
    subsetAt,u₃,u₂,read_old,read_new,Rule]

theorem stageAt (a V : Fin m) :
    Holds r s (rankStage a V).body ↔ Stage r (s a) (s V) := by
  let D := u (fresh m)
  let H := fresh (m+1)
  let i := u (fresh (m+2))
  let A := fresh (m+3)
  change Holds r s (existsF (existsF (conj (successor (u₂ a) D)
    (conj (functionOn H D) (conj (entry H (u₂ a) (u₂ V))
      (univ (univ (arr (entry (u₂ H) i A) (rankRule (u₂ H) i A))))))))).body ↔ _
  simp only [holds_ex,holds_conj,holds_successor,FiniteGraph.holds_functionOn,
    holds_entry,holds_univ,holds_arr,ruleAt,D,H,i,A,u₂,read_old,read_new,Stage]

theorem aboveAt (a : Fin m) :
    Holds r s (aboveOmega a).body ↔ ∃ w, r w (s a) ∧ ∀ i, r i w ↔ InOmega r i := by
  change Holds r s (existsF (conj (mem (fresh m) (u a))
    (univ (equivF (mem (fresh (m+1)) (u (fresh m))) (natural (fresh (m+1))))))).body ↔ _
  simp only [holds_ex,holds_conj,holds_univ,holds_equiv,holds_mem,holds_natural,
    read_new,read_old]

#print axioms stageAt
#print axioms aboveAt
end LTF.H6.Rank
