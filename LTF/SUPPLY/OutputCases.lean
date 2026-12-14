import LTF.SUPPLY.OutputInvert

/-! An exact matrix inversion retaining the two relation kinds.
The earlier coarser inversion remains available to uniqueness proofs. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.B.Internal (Clause)
open LTF.I.Translate
open LTF.I.Translate.PAInd
open LTF.I.Translate.Internal

variable {M : Type} [Ops M]

inductive ExactMatrixCase (d p : M) : M → Prop where
  | eq (a b q r : M)
      (left : Derived program (termRow a d (S (S d)) (high d) q))
      (right : Derived program (termRow b d (S (S d)) (high (S d)) r))
      (out : p = relationAt 0 d q r) : ExactMatrixCase d p (node 6 a b)
  | mem (a b q r : M)
      (left : Derived program (termRow a d (S (S d)) (high d) q))
      (right : Derived program (termRow b d (S (S d)) (high (S d)) r))
      (out : p = relationAt 1 d q r) : ExactMatrixCase d p (node 7 a b)
  | imp (a b q r : M) (left : Derived program (matrixRow a d q))
      (right : Derived program (matrixRow b d r)) (out : p = bin 3 q r) :
      ExactMatrixCase d p (node 8 a b)
  | both (a b q r : M) (left : Derived program (matrixRow a d q))
      (right : Derived program (matrixRow b d r)) (out : p = conj q r) :
      ExactMatrixCase d p (node 9 a b)
  | bot (out : p = botCode M) : ExactMatrixCase d p (node 10 (num 0) (num 0))
  | all (a b q r : M)
      (left : Derived program (termRow a d (S (S d)) (high (S d)) q))
      (right : Derived program (matrixRow b (S d) r))
      (out : p = allAt d q r) : ExactMatrixCase d p (node 11 a b)
  | ex (a b q r : M)
      (left : Derived program (termRow a d (S (S d)) (high (S d)) q))
      (right : Derived program (matrixRow b (S d) r))
      (out : p = exAt d q r) : ExactMatrixCase d p (node 12 a b)

variable [IsPA M]

private theorem exactMatrixHead (c : Clause) (hc : c ∈ program) (γ : Fin c.arity → M)
    {t d p : M} (eq : val γ c.head = matrixRow t d p)
    (l : Derived program (val γ c.lhs)) (r : Derived program (val γ c.rhs)) :
    ExactMatrixCase d p t := by
  rcases List.mem_append.mp hc with ht | hf
  · simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact (tagClash (i := 3) (j := 4) (by decide) eq).elim
  · simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change Fin 10 → M at γ
      change matrixRow (node 6 (γ 0) (γ 1)) (γ 2)
        (relationAt 0 (γ 2) (γ 3) (γ 4)) = _ at eq
      obtain ⟨rfl,rfl,rfl⟩ := matrixFields eq
      exact .eq (γ 0) (γ 1) (γ 3) (γ 4) l r rfl
    · change Fin 10 → M at γ
      change matrixRow (node 7 (γ 0) (γ 1)) (γ 2)
        (relationAt 1 (γ 2) (γ 3) (γ 4)) = _ at eq
      obtain ⟨rfl,rfl,rfl⟩ := matrixFields eq
      exact .mem (γ 0) (γ 1) (γ 3) (γ 4) l r rfl
    · change Fin 10 → M at γ
      change matrixRow (node 8 (γ 0) (γ 1)) (γ 2) (bin 3 (γ 3) (γ 4)) = _ at eq
      obtain ⟨rfl,rfl,rfl⟩ := matrixFields eq
      exact .imp (γ 0) (γ 1) (γ 3) (γ 4) l r rfl
    · change Fin 10 → M at γ
      change matrixRow (node 9 (γ 0) (γ 1)) (γ 2) (conj (γ 3) (γ 4)) = _ at eq
      obtain ⟨rfl,rfl,rfl⟩ := matrixFields eq
      exact .both (γ 0) (γ 1) (γ 3) (γ 4) l r rfl
    · change Fin 10 → M at γ
      change matrixRow (node 10 (num 0) (num 0)) (γ 2) (botCode M) = _ at eq
      obtain ⟨rfl,rfl,rfl⟩ := matrixFields eq
      exact .bot rfl
    · change Fin 10 → M at γ
      change matrixRow (node 11 (γ 0) (γ 1)) (γ 2) (allAt (γ 2) (γ 3) (γ 4)) = _ at eq
      obtain ⟨rfl,rfl,rfl⟩ := matrixFields eq
      exact .all (γ 0) (γ 1) (γ 3) (γ 4) l r rfl
    · change Fin 10 → M at γ
      change matrixRow (node 12 (γ 0) (γ 1)) (γ 2) (exAt (γ 2) (γ 3) (γ 4)) = _ at eq
      obtain ⟨rfl,rfl,rfl⟩ := matrixFields eq
      exact .ex (γ 0) (γ 1) (γ 3) (γ 4) l r rfl
    · exact (tagClash (i := 5) (j := 4) (by decide) eq).elim
    · exact (tagClash (i := 5) (j := 4) (by decide) eq).elim
    · exact (tagClash (i := 6) (j := 4) (by decide) eq).elim


theorem invertMatrixExact {c d p : M} (h : Derived program (matrixRow c d p)) :
    ExactMatrixCase d p c := by
  obtain ⟨u,hu,γ,e,l,r⟩ := unpack (B.HeadCheck.nonzero _ _) h
  exact exactMatrixHead u hu γ e l r

#print axioms invertMatrixExact
end LTF.SUPPLY.Output
