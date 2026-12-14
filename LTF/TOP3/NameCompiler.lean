import LTF.TOP3.NameBlock

/-! Verification is by simultaneous definable induction over the
actual sixteen Horn clauses. The conclusion concerns exactly the
output code supplied to the set-theory checker. -/
namespace LTF.TOP3.Command.Names.Decode
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source
open LTF.I.Translate.Internal (Fresh high emptyAt bin succAt opAt wrap)
open LTF.TOP3.Signs (available freshBound nextFresh leftFresh rightFresh)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
variable {σ τ η H ℓ X n r : M} {T : Table σ τ}
variable {J : Setup T η H ℓ X n r}

open LTF.I.Translate.Internal (relationAt botCode allAt exAt)
open LTF.I.Translate (formulas terms)

private theorem termsVerified (K : Kernels J.chain.series J.base r J.high)
    (c : B.Internal.Clause) (hc : c ∈ terms) : Stable (I.Translate.PAInd.Good (verified J)) c := by
  let U := verified J
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> intro γ l m <;> change Fin 10 → M at γ
  · exact (term_iff U (node 0 (γ 0) (num 0)) (add (γ 1) (S (γ 0))) (γ 2) (γ 3)
      (bin 0 (high (γ 1)) (γ 3))).mpr (termVariable (J := J) ..)
  · exact (term_iff U (node 1 (num 0) (num 0)) (γ 6) (γ 2) (γ 3)
      (emptyAt (γ 3))).mpr (termZero (J := J) ..)
  · have t := (term_iff U (γ 4) (γ 6) (S (γ 2)) (high (γ 2)) (γ 5)).mp l
    exact (term_iff U (node 2 (γ 4) (num 0)) (γ 6) (γ 2) (γ 3)
      (succAt (γ 2) (γ 3) (γ 5))).mpr (TermOK.succ (J := J) t)
  all_goals
    have a := (term_iff U (γ 0) (γ 2) (S (S (γ 3))) (high (γ 3)) (γ 5)).mp l
    have b := (term_iff U (γ 1) (γ 2) (S (S (γ 3))) (high (S (γ 3))) (γ 6)).mp m
  · exact (term_iff U (node 3 (γ 0) (γ 1)) (γ 2) (γ 3) (γ 4)
      (opAt B.ArithGraph.addition (γ 3) (γ 4) (γ 5) (γ 6))).mpr (plus (J := J) K a b)
  · exact (term_iff U (node 4 (γ 0) (γ 1)) (γ 2) (γ 3) (γ 4)
      (opAt B.ArithGraph.multiplication (γ 3) (γ 4) (γ 5) (γ 6))).mpr (times (J := J) K a b)
  · exact (term_iff U (node 5 (γ 0) (γ 1)) (γ 2) (γ 3) (γ 4)
      (opAt B.ArithGraph.exponentiation (γ 3) (γ 4) (γ 5) (γ 6))).mpr (power (J := J) K a b)

private theorem formulasVerified (c : B.Internal.Clause) (hc : c ∈ formulas) :
    Stable (I.Translate.PAInd.Good (verified J)) c := by
  let U := verified J
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro γ l m <;> change Fin 10 → M at γ
  · have a := (term_iff U (γ 0) (γ 2) (S (S (γ 2))) (high (γ 2)) (γ 3)).mp l
    have b := (term_iff U (γ 1) (γ 2) (S (S (γ 2))) (high (S (γ 2))) (γ 4)).mp m
    exact (matrix_iff U (node 6 (γ 0) (γ 1)) (γ 2) (relationAt 0 (γ 2) (γ 3) (γ 4))).mpr
      (termEq (J := J) a b)
  · have a := (term_iff U (γ 0) (γ 2) (S (S (γ 2))) (high (γ 2)) (γ 3)).mp l
    have b := (term_iff U (γ 1) (γ 2) (S (S (γ 2))) (high (S (γ 2))) (γ 4)).mp m
    exact (matrix_iff U (node 7 (γ 0) (γ 1)) (γ 2) (relationAt 1 (γ 2) (γ 3) (γ 4))).mpr
      (termLt (J := J) a b)
  · have a := (matrix_iff U (γ 0) (γ 2) (γ 3)).mp l
    have b := (matrix_iff U (γ 1) (γ 2) (γ 4)).mp m
    exact (matrix_iff U (node 8 (γ 0) (γ 1)) (γ 2) (bin 3 (γ 3) (γ 4))).mpr
      (MatrixOK.imp (J := J) a b)
  · have a := (matrix_iff U (γ 0) (γ 2) (γ 3)).mp l
    have b := (matrix_iff U (γ 1) (γ 2) (γ 4)).mp m
    exact (matrix_iff U (node 9 (γ 0) (γ 1)) (γ 2) (Command.conj (γ 3) (γ 4))).mpr
      (MatrixOK.both (J := J) a b)
  · exact (matrix_iff U (node 10 (num 0) (num 0)) (γ 2) (botCode M)).mpr
      (matrixBot (J := J) _)
  · have a := (term_iff U (γ 0) (γ 2) (S (S (γ 2))) (high (S (γ 2))) (γ 3)).mp l
    have b := (matrix_iff U (γ 1) (S (γ 2)) (γ 4)).mp m
    exact (matrix_iff U (node 11 (γ 0) (γ 1)) (γ 2) (allAt (γ 2) (γ 3) (γ 4))).mpr
      (matrixAll (J := J) a b)
  · have a := (term_iff U (γ 0) (γ 2) (S (S (γ 2))) (high (S (γ 2))) (γ 3)).mp l
    have b := (matrix_iff U (γ 1) (S (γ 2)) (γ 4)).mp m
    exact (matrix_iff U (node 12 (γ 0) (γ 1)) (γ 2) (exAt (γ 2) (γ 3) (γ 4))).mpr
      (matrixEx (J := J) a b)
  · have a := (matrix_iff U (γ 0) (γ 2) (γ 3)).mp l
    exact (block_iff U (num 0) (γ 0) (γ 2) (γ 3)).mpr (blockZero (J := J) a)
  · have a := (block_iff U (γ 5) (γ 0) (S (γ 2)) (γ 3)).mp l
    exact (block_iff U (S (γ 5)) (γ 0) (γ 2) (wrap (γ 2) (γ 3))).mpr
      (blockSucc (J := J) a)
  have a := (block_iff U (γ 5) (γ 0) (num 0) (γ 3)).mp l
  exact (answer_iff U (pair (γ 5) (γ 0)) (γ 3)).mpr ⟨_,_,rfl,a⟩

theorem ordinary (K : Kernels J.chain.series J.base r J.high)
    (read : sat (ext (pair k x) (ext p Fin.elim0)) I.Translate.ordinary) :
    BlockOK J k x (num 0) p := by
  have ok : Answer J (pair k x) p := by
    apply parallel (defined J) _ read
    intro c h
    rcases List.mem_append.mp h with c₁|c₂
    · exact termsVerified (J := J) K c c₁
    exact formulasVerified c c₂
  obtain ⟨a,b,e,h⟩ := ok
  obtain ⟨rfl,rfl⟩ := pair_inj e
  exact h

#print axioms ordinary
end LTF.TOP3.Command.Names.Decode
