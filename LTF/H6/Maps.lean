import LTF.B.Embedding

/-!
# Semantic forms of the set language graph tests

Expose the four clauses of mapsTo and all witnesses of iterateAt.
All variable positions and the underlying relation are arbitrary.
-/
namespace LTF.H6.FiniteGraph
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds)
variable {α : Type} {r : α → α → Prop} {s : Nat → α} {m : Nat}

def FunctionOn (r : α → α → Prop) (f D : α) :=
  (∀ w, r w f → ∃ i a, r i D ∧ Pair r w i a) ∧
  (∀ i, r i D → ∃ a, Entry r f i a ∧ ∀ b, Entry r f i b → a = b)

def Maps (r : α → α → Prop) (f D R : α) :=
  FunctionOn r f D ∧ ∀ i a, Entry r f i a → r a R

theorem holds_functionOn (f D : Fin m) :
    Holds r s (functionOn f D).body ↔ FunctionOn r (s f) (s D) := by
  change Holds r s (conj
    (univ (arr (mem (fresh m) (u f))
      (existsF (existsF (conj (mem (u (fresh (m+1))) (u₃ D))
        (orderedPair (u₂ (fresh m)) (u (fresh (m+1))) (fresh (m+2))))))))
    (univ (arr (mem (fresh m) (u D))
      (existsF (conj (entry (u₂ f) (u (fresh m)) (fresh (m+1)))
        (univ (arr (entry (u₃ f) (u₂ (fresh m)) (fresh (m+2)))
          (eq (u (fresh (m+1))) (fresh (m+2)))))))))).body ↔ _
  simp only [holds_conj,holds_univ,holds_arr,holds_mem,holds_ex,holds_pair,
    holds_entry,holds_eq,u₃,u₂,read_new,read_old,FunctionOn]

theorem holds_maps (f D R : Fin m) :
    Holds r s (mapsTo f D R).body ↔ Maps r (s f) (s D) (s R) := by
  change Holds r s (conj (functionOn f D)
    (univ (univ (arr (entry (u₂ f) (u (fresh m)) (fresh (m+1)))
      (mem (fresh (m+1)) (u₂ R)))))).body ↔ _
  simp only [holds_conj,holds_functionOn,holds_univ,holds_arr,holds_mem,holds_entry,
    u₂,read_new,read_old,Maps]

theorem holds_iterateAt (f e i : Fin m) :
    Holds r s (iterateAt f e i).body ↔
      ∃ j x y, B.IsSucc r (s i) j ∧ Entry r (s f) (s i) x ∧
        Entry r (s f) j y ∧ Entry r (s e) x y := by
  change Holds r s (existsF (existsF (existsF
    (conj (successor (u₃ i) (u₂ (fresh m)))
      (conj (entry (u₃ f) (u₃ i) (u (fresh (m+1))))
        (conj (entry (u₃ f) (u₂ (fresh m)) (fresh (m+2)))
          (entry (u₃ e) (u (fresh (m+1))) (fresh (m+2))))))))).body ↔ _
  simp only [holds_ex,holds_conj,holds_entry,holds_successor,u₃,u₂,read_new,read_old]

theorem holds_firstMoved (e l a : Fin m) :
    Holds r s (firstMoved e l a).body ↔
      r (s a) (s l) ∧ Holds r s (ordinal a).body ∧ ¬ Entry r (s e) (s a) (s a) ∧
        ∀ b, r b (s a) → Entry r (s e) b b := by
  change Holds r s (conj (mem a l) (conj (ordinal a) (conj (neg (entry e a a))
    (univ (arr (mem (fresh m) (u a)) (entry (u e) (fresh m) (fresh m))))))).body ↔ _
  have hn : Holds r s (neg (entry e a a)).body ↔ ¬ Holds r s (entry e a a).body := Iff.rfl
  simp only [holds_conj,holds_mem,hn,holds_entry,holds_univ,holds_arr,read_new,read_old]

#print axioms holds_maps
#print axioms holds_iterateAt
#print axioms holds_firstMoved
end LTF.H6.FiniteGraph
