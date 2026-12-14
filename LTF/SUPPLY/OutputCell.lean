import LTF.SUPPLY.TranslateTerms
import LTF.I.ReadingDef

/-! Source arithmetic cells for every derived internal matrix.
This construction depends only on source evaluation, independently
of any interpretation of primitive leaves in a Boolean table. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate
open LTF.I.Translate.PAInd
open LTF.I.Translate.Internal
open LTF.I.Translate.Source

variable {M : Type} [Ops M] [IsPA M]

def Canonical (c d : M) : Prop :=
  ∀ a, Drops a d (num 0) → Cell c a (Holds c a)

private theorem trueDef {n : Nat} : DP (M := M) (n := n) (fun _ => True) := by
  have d := dp_eq (n := n) (dt_const (num 0 : M)) (dt_const (num 0 : M))
  simpa using d

private def trivialReading : Reading M where
  graph := fun _ _ _ _ => True
  claim := fun _ _ _ => True
  closed := fun _ => True

private theorem trivialCoded : Coded (trivialReading (M := M)) := by
  constructor
  · dsimp only [trivialReading,Definable₄]
    exact trueDef
  · dsimp only [trivialReading,Definable₂]
    exact trueDef
  · dsimp only [trivialReading,Definable₂]
    exact trueDef
  · dsimp only [trivialReading,Definable]
    exact trueDef

theorem canonicalDef :
    DP (fun e : Fin 4 → M => Canonical (e 2) (e 1)) := by
  have h := (trivialCoded (M := M)).defined.matrix
  simpa only [inv,trivialReading,Mat,Canonical,and_true] using h

private theorem leftFresh (d : M) : Fresh d (S (S d)) (high d) :=
  ⟨d,rfl,le_refl _,lt_trans (lt_succ_self _) (lt_succ_self _)⟩

private theorem rightFresh (d : M) : Fresh d (S (S d)) (high (S d)) :=
  ⟨S d,rfl,le_of_lt (lt_succ_self _),lt_succ_self _⟩

theorem eqCanonical {x y d p q : M}
    (l : Derived program (termRow x d (S (S d)) (high d) p))
    (r : Derived program (termRow y d (S (S d)) (high (S d)) q)) :
    Canonical (node 6 x y) d := by
  intro a ha
  obtain ⟨v,hv,_⟩ := TranslateTerms.termSound l a ha (leftFresh d)
  obtain ⟨w,hw,_⟩ := TranslateTerms.termSound r a ha (rightFresh d)
  exact (eqCell hv hw).canonical

theorem ltCanonical {x y d p q : M}
    (l : Derived program (termRow x d (S (S d)) (high d) p))
    (r : Derived program (termRow y d (S (S d)) (high (S d)) q)) :
    Canonical (node 7 x y) d := by
  intro a ha
  obtain ⟨v,hv,_⟩ := TranslateTerms.termSound l a ha (leftFresh d)
  obtain ⟨w,hw,_⟩ := TranslateTerms.termSound r a ha (rightFresh d)
  exact (ltCell hv hw).canonical

theorem impCanonical {x y d : M} (l : Canonical x d) (r : Canonical y d) :
    Canonical (node 8 x y) d :=
  fun a ha => (impCell (l a ha) (r a ha)).canonical

theorem bothCanonical {x y d : M} (l : Canonical x d) (r : Canonical y d) :
    Canonical (node 9 x y) d :=
  fun a ha => (conjCell (l a ha) (r a ha)).canonical

theorem allCanonical {x y d p : M}
    (l : Derived program (termRow x d (S (S d)) (high (S d)) p))
    (r : Canonical y (S d)) : Canonical (node 11 x y) d := by
  intro a ha
  obtain ⟨v,hv,_⟩ := TranslateTerms.termSound l a ha (rightFresh d)
  exact (allCell hv (fun i => r _ (drops_next i ha))).canonical

theorem exCanonical {x y d p : M}
    (l : Derived program (termRow x d (S (S d)) (high (S d)) p))
    (r : Canonical y (S d)) : Canonical (node 12 x y) d := by
  intro a ha
  obtain ⟨v,hv,_⟩ := TranslateTerms.termSound l a ha (rightFresh d)
  exact (exCell hv (fun i => r _ (drops_next i ha))).canonical

private def cellInv : PAInd.Inv M where
  term := fun _ _ _ _ _ => True
  matrix := fun c d _ => Canonical c d
  block := fun _ _ _ _ => True
  answer := fun _ _ => True

private theorem cellDefined : Defined (cellInv (M := M)) where
  term := trueDef
  matrix := canonicalDef
  block := trueDef
  answer := trueDef

private def Checked (x : M) : Prop := Derived program x ∧ Good cellInv x

private theorem checkedDef : Definable (Checked (M := M)) :=
  dp_and (derivedDef program) cellDefined.good

private theorem checkedRules (c : B.Internal.Clause) (hc : c ∈ program) :
    Stable (Checked (M := M)) c := by
  intro γ l r
  refine ⟨derivedStep c hc γ l.1 r.1,?_⟩
  rcases List.mem_append.mp hc with ht | hf
  · simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals change Fin 10 → M at γ
    all_goals exact (term_iff cellInv _ _ _ _ _).mpr trivial
  · simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals change Fin 10 → M at γ
    · exact (matrix_iff cellInv _ _ _).mpr (eqCanonical l.1 r.1)
    · exact (matrix_iff cellInv _ _ _).mpr (ltCanonical l.1 r.1)
    · exact (matrix_iff cellInv _ _ _).mpr
        (impCanonical ((matrix_iff cellInv _ _ _).mp l.2)
          ((matrix_iff cellInv _ _ _).mp r.2))
    · exact (matrix_iff cellInv _ _ _).mpr
        (bothCanonical ((matrix_iff cellInv _ _ _).mp l.2)
          ((matrix_iff cellInv _ _ _).mp r.2))
    · exact (matrix_iff cellInv _ _ _).mpr (fun a _ => (Source.bot a).canonical)
    · exact (matrix_iff cellInv _ _ _).mpr
        (allCanonical l.1 ((matrix_iff cellInv _ _ _).mp r.2))
    · exact (matrix_iff cellInv _ _ _).mpr
        (exCanonical l.1 ((matrix_iff cellInv _ _ _).mp r.2))
    · exact (block_iff cellInv _ _ _ _).mpr trivial
    · exact (block_iff cellInv _ _ _ _).mpr trivial
    · exact (answer_iff cellInv _ _).mpr trivial

private theorem checkedZero : Checked (num 0 : M) :=
  ⟨(satDerived (M := M) Fin.elim0 program (.num 0)).mp
    (sound (B.Internal.Horn.zero program) Fin.elim0),.inl rfl⟩

theorem matrixCell {c d p a : M} (h : Derived program (matrixRow c d p))
    (drops : Drops a d (num 0)) : Cell c a (Holds c a) := by
  have all : Checked (matrixRow c d p) :=
    horn checkedDef checkedZero checkedRules (ext (matrixRow c d p) Fin.elim0) (.var 0) h
  exact ((matrix_iff cellInv c d p).mp all.2) a drops

#print axioms matrixCell
end LTF.SUPPLY.Output
