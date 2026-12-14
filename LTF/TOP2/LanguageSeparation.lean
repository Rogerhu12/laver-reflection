import LTF.TOP2.LanguageRank

/-!
# One closed separation instance for the language

The separated variable is slot 0. Slot 1 keeps the internal width while
the formula quantifies over all constructor-closed sets. This is a
fixed matrix of the same ZF scheme used by the proof checker.
-/
namespace LTF.TOP2
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers
variable {α : Type} {r : α → α → Prop} {θ : Nat → α}

private theorem unbind {p : B.Fm} {k : Nat}
    (h : Holds r θ (bindBelow p k)) : Holds r θ p := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [bindBelow] at h
    split at h
    · have same : setAt θ k (θ k) = θ := by
        funext i
        by_cases e : i = k <;> simp [setAt,e]
      have u : Holds r (setAt θ k (θ k)) (bindBelow p k) := h (θ k)
      rw [same] at u
      exact ih u
    · exact ih h

/-- Evaluate one closed instance with any assignment of its parameters.
Neither of the two auxiliary variables can change the matrix. -/
theorem separate {p : B.Fm} (valid : B.Valid r (B.ZAx.sep p).form)
    (θ : Nat → α) (D : α) :
    G.Row r (fun x => r x D ∧ Holds r (setAt θ 0 x) p) := by
  let a := span p + 2
  let b := a + 1
  have body : Holds r θ (separation p) :=
    unbind (k := span (separation p)) (valid θ)
  change (∀ d : α, Holds r (setAt θ a d) (exF b
    (.all 0 (iffF (.mem 0 b) (andF (.mem 0 a) p))))) at body
  have ex := body D
  rw [B.holds_exF] at ex
  obtain ⟨F,h⟩ := ex
  let σ := setAt (setAt θ a D) b F
  refine ⟨F,fun x => ?_⟩
  have test : Holds r (setAt σ 0 x) (iffF (.mem 0 b) (andF (.mem 0 a) p)) := h x
  rw [B.holds_iffF,B.holds_andF] at test
  have ha : a ≠ 0 := by unfold a; omega
  have hb : b ≠ 0 := by unfold b; omega
  have hab : a ≠ b := by unfold b; omega
  have d : setAt σ 0 x a = D := by simp [σ,setAt,ha,hab]
  have f : setAt σ 0 x b = F := by simp [σ,setAt,hb]
  change (r x (setAt σ 0 x b) ↔ r x (setAt σ 0 x a) ∧ Holds r (setAt σ 0 x) p) at test
  rw [d,f] at test
  refine test.trans (and_congr Iff.rfl (B.Fm.holds_congr p ?_))
  intro i hi
  have small : i < span p := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [above ge] at hi
    contradiction
  have ia : i ≠ a := by unfold a; omega
  have ib : i ≠ b := by unfold b a; omega
  simp only [σ,setAt,ite_eq_right ib,ite_eq_right ia]

open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula

def languageMatrix : Scoped 2 :=
  univ (arr (generated (u (1 : Fin 2)) (fresh 2)) (mem (u (0 : Fin 2)) (fresh 2)))

theorem holds_languageMatrix :
    Holds r θ languageMatrix.body ↔ ∀ G, Generated r (θ 1) G → r (θ 0) G := by
  simp only [languageMatrix,holds_univ,holds_arr,holds_generated,holds_mem,read_old,read_new]
  <;> rfl

/-- The identical closed axiom works at every internal width and bound. -/
theorem languageRow (valid : B.Valid r (B.ZAx.sep languageMatrix.body).form)
    (n V : α) : G.Row r (fun p => r p V ∧ ∀ G, Generated r n G → r p G) := by
  obtain ⟨F,h⟩ := separate valid (fun _ => n) V
  refine ⟨F,fun p => ?_⟩
  exact (h p).trans (and_congr Iff.rfl holds_languageMatrix)

theorem languageOfSeparation {l V n : α} (lim : G.Limit r l) (stage : H6.Rank.Stage r l V)
    (hn : InOmega r n) (valid : B.Valid r (B.ZAx.sep languageMatrix.body).form) :
    ∃ F, Language r n F :=
  languageOfStage lim stage hn (languageRow valid n V)

#print axioms separate
#print axioms languageOfSeparation
end LTF.TOP2
