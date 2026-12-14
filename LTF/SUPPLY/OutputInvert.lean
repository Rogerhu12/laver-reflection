import LTF.SUPPLY.OutputSyntax

/-! One-step inversions of arbitrary internal translation derivations.
The alternatives retain the actual forced child rows. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.B.Internal (Clause)
open LTF.I.Translate
open LTF.I.Translate.PAInd
open LTF.I.Translate.Internal

variable {M : Type} [Ops M]

inductive TermCase (d j z p : M) : M → Prop where
  | var (i l : M) (depth : d = add l (S i)) (out : p = bin 0 (high l) z) :
      TermCase d j z p (node 0 i (num 0))
  | zero (out : p = emptyAt z) : TermCase d j z p (node 1 (num 0) (num 0))
  | succ (a q : M)
      (child : Derived program (termRow a d (S j) (high j) q))
      (out : p = Internal.succAt j z q) : TermCase d j z p (node 2 a (num 0))
  | op (o : Op) (a b q r : M)
      (left : Derived program (termRow a d (S (S j)) (high j) q))
      (right : Derived program (termRow b d (S (S j)) (high (S j)) r))
      (out : p = operation o j z q r) : TermCase d j z p (node o.tag a b)

inductive MatrixCase (d p : M) : M → Prop where
  | relation (k : Nat) (a b q r : M)
      (left : Derived program (termRow a d (S (S d)) (high d) q))
      (right : Derived program (termRow b d (S (S d)) (high (S d)) r))
      (out : p = relationAt k d q r) : MatrixCase d p (node (6+k) a b)
  | imp (a b q r : M) (left : Derived program (matrixRow a d q))
      (right : Derived program (matrixRow b d r)) (out : p = bin 3 q r) :
      MatrixCase d p (node 8 a b)
  | both (a b q r : M) (left : Derived program (matrixRow a d q))
      (right : Derived program (matrixRow b d r)) (out : p = conj q r) :
      MatrixCase d p (node 9 a b)
  | bot (out : p = botCode M) : MatrixCase d p (node 10 (num 0) (num 0))
  | all (a b q r : M)
      (left : Derived program (termRow a d (S (S d)) (high (S d)) q))
      (right : Derived program (matrixRow b (S d) r))
      (out : p = allAt d q r) : MatrixCase d p (node 11 a b)
  | ex (a b q r : M)
      (left : Derived program (termRow a d (S (S d)) (high (S d)) q))
      (right : Derived program (matrixRow b (S d) r))
      (out : p = exAt d q r) : MatrixCase d p (node 12 a b)

variable [IsPA M]

theorem termFields {a b c d e x y z u v : M}
    (h : termRow a b c d e = termRow x y z u v) :
    a = x ∧ b = y ∧ c = z ∧ d = u ∧ e = v := by
  have h1 := pair_inj (pair_inj h).2
  have h2 := pair_inj h1.2
  have h3 := pair_inj h2.2
  have h4 := pair_inj h3.2
  exact ⟨h1.1,h2.1,h3.1,h4.1,(pair_inj h4.2).1⟩

theorem matrixFields {a b c x y z : M} (h : matrixRow a b c = matrixRow x y z) :
    a = x ∧ b = y ∧ c = z := by
  have h1 := pair_inj (pair_inj h).2
  have h2 := pair_inj h1.2
  exact ⟨h1.1,h2.1,(pair_inj h2.2).1⟩

private theorem valueEval (γ : Fin 10 → M) (t d j z p : I.Program.T) :
    val γ (value t d j z p) =
      termRow (val γ t) (val γ d) (val γ j) (val γ z) (val γ p) := rfl

private theorem exEval (γ : Fin 10 → M) (i p : I.Program.T) :
    val γ (I.Program.exF i p) = someAt (val γ i) (val γ p) := rfl

private theorem andEval (γ : Fin 10 → M) (p q : I.Program.T) :
    val γ (I.Program.andF p q) = conj (val γ p) (val γ q) := rfl

private theorem locEval (γ : Fin 10 → M) (i : Nat) (x p : I.Program.T) :
    val γ (localize i x p) = loc i (val γ x) (val γ p) := rfl

private theorem binaryValue (tag : Nat) (g : B.ArithGraph.Ternary) (γ : Fin 10 → M) :
    val γ (binary tag g).head =
      termRow (node tag (γ 0) (γ 1)) (γ 2) (γ 3) (γ 4)
        (opAt g (γ 3) (γ 4) (γ 5) (γ 6)) := by
  simp only [binary,I.Program.two,valueEval,exEval,andEval,locEval] <;> rfl

private theorem binaryCase (o : Op) (g : B.ArithGraph.Ternary)
    (template : o.template = (g (j := 3) 0 1 2).body) (γ : Fin 10 → M)
    {t d j z p : M} (eq : val γ (binary o.tag g).head = termRow t d j z p)
    (l : Derived program (val γ (binary o.tag g).lhs))
    (r : Derived program (val γ (binary o.tag g).rhs)) : TermCase d j z p t := by
  rw [binaryValue] at eq
  unfold opAt at eq
  rw [← template] at eq
  change termRow (node o.tag (γ 0) (γ 1)) (γ 2) (γ 3) (γ 4)
    (operation o (γ 3) (γ 4) (γ 5) (γ 6)) = _ at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := termFields eq
  exact .op o (γ 0) (γ 1) (γ 5) (γ 6) l r rfl

private theorem termHead (c : Clause) (hc : c ∈ program) (γ : Fin c.arity → M)
    {t d j z p : M} (eq : val γ c.head = termRow t d j z p)
    (l : Derived program (val γ c.lhs)) (r : Derived program (val γ c.rhs)) :
    TermCase d j z p t := by
  rcases List.mem_append.mp hc with ht | hf
  · simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · change Fin 10 → M at γ
      change termRow (node 0 (γ 0) (num 0)) (add (γ 1) (S (γ 0)))
        (γ 2) (γ 3) (bin 0 (high (γ 1)) (γ 3)) = _ at eq
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := termFields eq
      exact .var _ _ rfl rfl
    · change Fin 10 → M at γ
      change termRow (node 1 (num 0) (num 0)) (γ 6) (γ 2) (γ 3)
        (emptyAt (γ 3)) = _ at eq
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := termFields eq
      exact .zero rfl
    · change Fin 10 → M at γ
      change termRow (node 2 (γ 4) (num 0)) (γ 6) (γ 2) (γ 3)
        (Internal.succAt (γ 2) (γ 3) (γ 5)) = _ at eq
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := termFields eq
      exact .succ (γ 4) (γ 5) l rfl
    · exact binaryCase .plus B.ArithGraph.addition rfl γ eq l r
    · exact binaryCase .times B.ArithGraph.multiplication rfl γ eq l r
    · exact binaryCase .power B.ArithGraph.exponentiation rfl γ eq l r
  · simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact (tagClash (i := 4) (j := 3) (by decide) eq).elim
      | exact (tagClash (i := 5) (j := 3) (by decide) eq).elim
      | exact (tagClash (i := 6) (j := 3) (by decide) eq).elim

private theorem matrixHead (c : Clause) (hc : c ∈ program) (γ : Fin c.arity → M)
    {t d p : M} (eq : val γ c.head = matrixRow t d p)
    (l : Derived program (val γ c.lhs)) (r : Derived program (val γ c.rhs)) :
    MatrixCase d p t := by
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
      exact .relation 0 (γ 0) (γ 1) (γ 3) (γ 4) l r rfl
    · change Fin 10 → M at γ
      change matrixRow (node 7 (γ 0) (γ 1)) (γ 2)
        (relationAt 1 (γ 2) (γ 3) (γ 4)) = _ at eq
      obtain ⟨rfl,rfl,rfl⟩ := matrixFields eq
      exact .relation 1 (γ 0) (γ 1) (γ 3) (γ 4) l r rfl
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

theorem invertTerm {t d j z p : M} (h : Derived program (termRow t d j z p)) :
    TermCase d j z p t := by
  obtain ⟨c,hc,γ,e,l,r⟩ := unpack (B.HeadCheck.nonzero _ _) h
  exact termHead c hc γ e l r

theorem invertMatrix {c d p : M} (h : Derived program (matrixRow c d p)) :
    MatrixCase d p c := by
  obtain ⟨u,hu,γ,e,l,r⟩ := unpack (B.HeadCheck.nonzero _ _) h
  exact matrixHead u hu γ e l r

#print axioms invertTerm
#print axioms invertMatrix
end LTF.SUPPLY.Output
