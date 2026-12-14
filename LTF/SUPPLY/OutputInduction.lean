import LTF.SUPPLY.OutputBoolean
import LTF.SUPPLY.MatrixLeaves

/-! Strong induction on the actual internal target code.
Only the non-Boolean constructor step remains an input. The Boolean
step constructs a common table from strictly smaller negative leaves. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.PAInd
open LTF.H6
open LTF.H6.Binders (Pos)
open LTF.SUPPLY.TranslatePositive (Input)

variable {M : Type} [Ops M]

/-- Both forced signs, at every numerical input assignment. -/
def CodeReads (p : M) : Prop :=
  ∀ c d a e, Derived program (matrixRow c d p) →
    Input a d e → Assignment.Admissible (Tower.names (num 0)) e →
    (Pos p e → Holds c a) ∧ (MatrixLeaves.Neg p e → ¬ Holds c a)

def PrimitiveCode (p : M) : Prop :=
  ∃ i q, p = unary 2 (bin 4 i q)

/-- The exact remaining constructor step; all child codes must be
strictly smaller in the supplied PA model. -/
def PrimitiveStep : Prop :=
  ∀ (p : M), (∀ q, lt q p → CodeReads q) → PrimitiveCode p → CodeReads p

variable [IsPA M]

theorem negativeDef : Definable₂ (MatrixLeaves.Neg (M := M)) := by
  let p : Laver.Arith.Form 2 :=
    Free.negF Tower.selector (.num 0) (.var 0) (.var 1)
  have spec (e : Fin 2 → M) : sat e p ↔ MatrixLeaves.Neg (e 0) (e 1) :=
    Free.sat_neg e Tower.selector (.num 0) (.var 0) (.var 1)
  have eq : (fun e : Fin 2 → M => MatrixLeaves.Neg (e 0) (e 1)) =
      (fun e => sat e p) := funext fun e => propext (spec e).symm
  unfold Definable₂
  rw [eq]
  exact dp_sat p (fun e => e) dt_var

private theorem inputDef :
    Definable₄ (fun a d e (_ : M) => Input a d e) := by
  unfold Definable₄ Input high History.beta Names.ord Gets S
  repeat' first
    | apply Assignment.dpLookup
    | apply H.dp_drops
    | apply dt_pair
    | apply dt_add
    | apply dt_mul
    | apply dt_pow
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

private theorem dpInput {n : Nat} {f g h : (Fin n → M) → M}
    (hf : DT f) (hg : DT g) (hh : DT h) :
    DP (fun e => Input (f e) (g e) (h e)) :=
  app₄ inputDef hf hg hh hh

private theorem admissibleDef :
    Definable (Assignment.Admissible (Tower.names (num 0)) (M := M)) := by
  unfold Definable Assignment.Admissible Tower.names
  repeat' first
    | apply app₂ FiniteGraph.domainDef
    | apply Assignment.dpLookup
    | apply dp_all
    | apply dp_imp
    | apply dt_var
    | apply dt_const

/-- Definability is explicit, so the following induction covers
nonstandard target codes as well as standard finite formulas. -/
theorem codeReadsDef : Definable (CodeReads (M := M)) := by
  have der := derivedDef (M := M) program
  unfold Definable CodeReads matrixRow
  repeat' first
    | apply app₁ der
    | apply dpInput
    | apply app₁ admissibleDef
    | apply app₂ MatrixLeaves.positiveDef
    | apply app₂ negativeDef
    | apply app₂ holdsDef
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_and
    | apply dt_pair
    | apply dt_var
    | apply dt_const

/-- A negative-root matrix is either a conjunction intermediate
or the negation of a universal leaf. -/
theorem negativeMatrixShape {c d leaf : M}
    (h : Derived program (matrixRow c d (unary 2 leaf))) :
    (∃ p q, leaf = bin 3 p q) ∨ (∃ i q, leaf = bin 4 i q) := by
  cases invertMatrix h with
  | relation k a b p q l r out =>
    exact .inr ⟨_,_,unaryInj (k := 2) out⟩
  | imp a b p q l r out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) p q leaf out.symm).elim
  | both a b p q l r out =>
    exact .inl ⟨p,unary 2 q,unaryInj (k := 2) out⟩
  | bot out =>
    exact .inr ⟨_,_,unaryInj (k := 2) out⟩
  | all a b p q l r out =>
    exact .inr ⟨_,_,unaryInj (k := 2) out⟩
  | ex a b p q l r out =>
    exact .inr ⟨_,_,unaryInj (k := 2) out⟩

theorem translatedLeafShape {c d leaf : M}
    (h : Derived program (matrixRow c d (unary 2 leaf)))
    (primitive : Free.Leaf leaf) : ∃ i q, leaf = bin 4 i q := by
  rcases negativeMatrixShape h with ⟨p,q,shape⟩ | shape
  · obtain ⟨i,j,leafShape⟩ := primitive
    rcases leafShape with leafShape | leafShape | leafShape
    · exact (tagClash (i := 3) (j := 0) (by decide) (shape.symm.trans leafShape)).elim
    · exact (tagClash (i := 3) (j := 1) (by decide) (shape.symm.trans leafShape)).elim
    · exact (tagClash (i := 3) (j := 4) (by decide) (shape.symm.trans leafShape)).elim
  · exact shape

/-- At a Boolean target, every translated primitive leaf used by
the common table has a negative root strictly below that target. -/
theorem nonprimitiveReads {p : M}
    (ih : ∀ q, lt q p → CodeReads q) (shape : ¬ PrimitiveCode p) : CodeReads p := by
  intro c d a e h input admissible
  obtain ⟨t,laws,leaves,forced⟩ := MatrixLeaves.common d a e (S p) (by
    intro leaf _ isLeaf small c' derived
    rcases lt_succ.mp small with smaller | equal
    · exact ih _ smaller c' d a e derived input admissible
    · obtain ⟨i,q,tag⟩ := translatedLeafShape derived isLeaf
      exact (shape ⟨i,q,equal.symm.trans (congrArg (unary 2) tag)⟩).elim)
  have value := matrixValue h input.1 laws leaves (lt_succ_self p)
  have force := forced p (lt_succ_self p)
  exact ⟨fun yes => value.mp (force.1 yes),
    fun no truth => force.2 no (value.mpr truth)⟩

/-- PA strong induction closes all Boolean cases. Its sole premise
is the primitive constructor step, with strictly smaller-code access. -/
theorem codeReads (primitive : PrimitiveStep (M := M)) (p : M) : CodeReads p := by
  apply strong_induction_on p codeReadsDef
  intro q ih
  by_cases shape : PrimitiveCode q
  · exact primitive q ih shape
  · exact nonprimitiveReads ih shape

#print axioms codeReadsDef
#print axioms translatedLeafShape
#print axioms nonprimitiveReads
#print axioms codeReads
end LTF.SUPPLY.Output
