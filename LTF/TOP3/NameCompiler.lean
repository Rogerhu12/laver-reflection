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

private theorem rowValue (γ : Fin 10 → M) (t d j z p : I.Program.T) :
    val γ (I.Translate.value t d j z p) =
      termRow (val γ t) (val γ d) (val γ j) (val γ z) (val γ p) := rfl

private theorem existsValue (γ : Fin 10 → M) (i p : I.Program.T) :
    val γ (I.Program.exF i p) = I.Translate.Internal.someAt (val γ i) (val γ p) := rfl

private theorem andValue (γ : Fin 10 → M) (p q : I.Program.T) :
    val γ (I.Program.andF p q) = I.Translate.Internal.conj (val γ p) (val γ q) := rfl

private theorem localizedValue (γ : Fin 10 → M) (i : Nat) (x p : I.Program.T) :
    val γ (I.Translate.localize i x p) = I.Translate.Internal.loc i (val γ x) (val γ p) := rfl

private theorem headBinary (tag : Nat) (g : B.ArithGraph.Ternary) (γ : Fin 10 → M) :
    val γ (I.Translate.binary tag g).head =
      termRow (node tag (γ 0) (γ 1)) (γ 2) (γ 3) (γ 4)
        (opAt g (γ 3) (γ 4) (γ 5) (γ 6)) := by
  simp only [I.Translate.binary,I.Program.two,rowValue,existsValue,andValue,localizedValue] <;> rfl

private theorem binaryVerified (tag : Nat) (op : B.ArithGraph.Ternary)
    (run : ∀ {x y d j z p q : M},
      TermOK J x d (S (S j)) (high j) p →
      TermOK J y d (S (S j)) (high (S j)) q →
      TermOK J (node tag x y) d j z (opAt op j z p q)) :
    Stable (I.Translate.PAInd.Good (verified J)) (I.Translate.binary tag op) := by
  intro γ l m
  change Fin 10 → M at γ
  let U := verified J
  have a := (term_iff U (γ 0) (γ 2) (S (S (γ 3))) (high (γ 3)) (γ 5)).mp l
  have b := (term_iff U (γ 1) (γ 2) (S (S (γ 3))) (high (S (γ 3))) (γ 6)).mp m
  have out := (term_iff U (node tag (γ 0) (γ 1)) (γ 2) (γ 3) (γ 4)
    (opAt op (γ 3) (γ 4) (γ 5) (γ 6))).mpr
    (run (x := γ 0) (y := γ 1) (d := γ 2) (j := γ 3) (z := γ 4)
      (p := γ 5) (q := γ 6) a b)
  have eq := congrArg (I.Translate.PAInd.Good U) (headBinary tag op γ).symm
  exact Eq.mp eq out

private theorem termsVerified (K : Kernels J.chain.series J.base r J.high)
    (c : B.Internal.Clause) (hc : c ∈ terms) : Stable (I.Translate.PAInd.Good (verified J)) c := by
  let U := verified J
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · intro γ l m
    change Fin 10 → M at γ
    exact (term_iff U (node 0 (γ 0) (num 0)) (add (γ 1) (S (γ 0))) (γ 2) (γ 3)
      (bin 0 (high (γ 1)) (γ 3))).mpr (termVariable (J := J) (γ 0) (γ 1) (γ 2) (γ 3))
  · intro γ l m
    change Fin 10 → M at γ
    exact (term_iff U (node 1 (num 0) (num 0)) (γ 6) (γ 2) (γ 3)
      (emptyAt (γ 3))).mpr (termZero (J := J) (γ 6) (γ 2) (γ 3))
  · intro γ l m
    change Fin 10 → M at γ
    have t := (term_iff U (γ 4) (γ 6) (S (γ 2)) (high (γ 2)) (γ 5)).mp l
    exact (term_iff U (node 2 (γ 4) (num 0)) (γ 6) (γ 2) (γ 3)
      (succAt (γ 2) (γ 3) (γ 5))).mpr (TermOK.succ (J := J) t)
  · exact binaryVerified (J := J) 3 B.ArithGraph.addition
      (fun {x y d j z p q} a b => plus (J := J) (x := x) (y := y) (d := d) (j := j)
        (z := z) (p := p) (q := q) K a b)
  · exact binaryVerified (J := J) 4 B.ArithGraph.multiplication
      (fun {x y d j z p q} a b => times (J := J) (x := x) (y := y) (d := d) (j := j)
        (z := z) (p := p) (q := q) K a b)
  · exact binaryVerified (J := J) 5 B.ArithGraph.exponentiation
      (fun {x y d j z p q} a b => power (J := J) (x := x) (y := y) (d := d) (j := j)
        (z := z) (p := p) (q := q) K a b)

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

private theorem allVerified (K : Kernels J.chain.series J.base r J.high) :
    ∀ c ∈ program, Stable (I.Translate.PAInd.Good (verified J)) c := by
  intro c h
  change c ∈ terms ++ formulas at h
  rcases List.mem_append.mp h with c₁|c₂
  · exact termsVerified (J := J) K c c₁
  exact formulasVerified (J := J) c c₂

theorem ordinary (K : Kernels J.chain.series J.base r J.high)
    (read : sat (LTF.A.Model.ext (pair k x) (LTF.A.Model.ext p Fin.elim0)) I.Translate.ordinary) :
    BlockOK J k x (num 0) p := by
  have ok : Answer J (pair k x) p :=
    parallel (R := verified J) (r := pair k x) (q := p) (defined J) (allVerified (J := J) K) read
  obtain ⟨a,b,e,h⟩ := ok
  obtain ⟨rfl,rfl⟩ := pair_inj e
  exact h

#print axioms ordinary
end LTF.TOP3.Command.Names.Decode
