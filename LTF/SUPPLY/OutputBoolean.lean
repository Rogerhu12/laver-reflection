import LTF.SUPPLY.OutputLeaf
import LTF.SUPPLY.OutputCell
import LTF.H6.Free
import LTF.H.Length

/-! Read the entire internal Boolean skeleton against one table.
Primitive leaves are supplied once per code; implication and all
three intermediate nodes of conjunction use that same table. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate
open LTF.I.Translate.PAInd
open LTF.I.Translate.Internal
open LTF.I.Translate.Source

variable {M : Type} [Ops M]

def LeafValues (d a n t : M) : Prop :=
  ∀ leaf, lt leaf n → H6.Free.Leaf leaf → lt (unary 2 leaf) n →
    (∃ c, Derived program (matrixRow c d (unary 2 leaf))) →
    (bit t leaf ↔ LeafValue d a leaf)

def MatrixValue (c d p : M) : Prop :=
  ∀ a, Drops a d (num 0) → ∀ n t,
    H6.Free.Laws n t → LeafValues d a n t → lt p n → (bit t p ↔ Holds c a)

variable [IsPA M]

private theorem doubleNegImp (P Q : Prop) : (¬ (P → ¬ Q)) ↔ P ∧ Q := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · exact Classical.byContradiction (fun no => h (fun yes => (no yes).elim))
    · exact Classical.byContradiction (fun no => h (fun _ => no))
  · exact fun h no => no h.1 h.2

theorem conjunctionBounds {p q n : M} (h : lt (conj p q) n) :
    lt p n ∧ lt q n := by
  have hi := lt_trans (H6.Choice.negSmall (bin 3 p (unary 2 q))) h
  have hn := lt_trans (H6.Choice.rightSmall 3 p (unary 2 q)) hi
  exact ⟨lt_trans (H6.Choice.leftSmall 3 p (unary 2 q)) hi,
    lt_trans (H6.Choice.negSmall q) hn⟩

theorem conjunctionLaws {p q n t : M} (laws : H6.Free.Laws n t)
    (h : lt (conj p q) n) : bit t (conj p q) ↔ bit t p ∧ bit t q := by
  have hi := lt_trans (H6.Choice.negSmall (bin 3 p (unary 2 q))) h
  have hn := lt_trans (H6.Choice.rightSmall 3 p (unary 2 q)) hi
  have outer := (laws _ h (bin 3 p (unary 2 q))).1 rfl
  have middle := (laws _ hi p).2 (unary 2 q) rfl
  have inner := (laws _ hn q).1 rfl
  exact outer.trans ((not_congr
    (middle.trans (imp_congr Iff.rfl inner))).trans (doubleNegImp _ _))

theorem primitiveValue {c d p : M} (h : Derived program (matrixRow c d p))
    (shape : ∃ i q, p = unary 2 (bin 4 i q)) : MatrixValue c d p := by
  intro a _ n t laws leaves bound
  obtain ⟨i,q,rfl⟩ := shape
  have small := lt_trans (H6.Choice.negSmall (bin 4 i q)) bound
  have leaf : H6.Free.Leaf (bin 4 i q) := ⟨i,q,.inr (.inr rfl)⟩
  have read := leaves _ small leaf bound ⟨c,h⟩
  have neg := (laws _ bound (bin 4 i q)).1 rfl
  exact neg.trans ((not_congr read).trans (negLeafValue_iff h))

theorem implicationValue {x y d p q : M}
    (hl : Derived program (matrixRow x d p)) (hr : Derived program (matrixRow y d q))
    (l : MatrixValue x d p) (r : MatrixValue y d q) :
    MatrixValue (node 8 x y) d (bin 3 p q) := by
  intro a ha n t laws leaves bound
  have cell := impCell (matrixCell hl ha) (matrixCell hr ha)
  have lp := l a ha n t laws leaves
    (lt_trans (H6.Choice.leftSmall 3 p q) bound)
  have rq := r a ha n t laws leaves
    (lt_trans (H6.Choice.rightSmall 3 p q) bound)
  exact ((laws _ bound p).2 q rfl).trans
    ((imp_congr lp rq).trans cell.truth.symm)

theorem conjunctionValue {x y d p q : M}
    (hl : Derived program (matrixRow x d p)) (hr : Derived program (matrixRow y d q))
    (l : MatrixValue x d p) (r : MatrixValue y d q) :
    MatrixValue (node 9 x y) d (conj p q) := by
  intro a ha n t laws leaves bound
  have cell := conjCell (matrixCell hl ha) (matrixCell hr ha)
  have small := conjunctionBounds bound
  have lp := l a ha n t laws leaves small.1
  have rq := r a ha n t laws leaves small.2
  exact (conjunctionLaws laws bound).trans ((and_congr lp rq).trans cell.truth.symm)

private theorem falseDef {n : Nat} : DP (M := M) (n := n) (fun _ => False) := by
  have d := dp_not
    (dp_eq (n := n) (dt_const (num 0 : M)) (dt_const (num 0 : M)))
  simpa using d

private theorem valueDef :
    DP (fun e : Fin 4 → M => MatrixValue (e 2) (e 1) (e 0)) := by
  have der := derivedDef (M := M) program
  have truth := holdsDef (M := M)
  unfold MatrixValue LeafValues H6.Free.Laws H6.Free.Leaf
    matrixRow unary H6.Choice.negCode H6.Diagonal.atom
  repeat' first
    | apply falseDef
    | apply dpLeafValue
    | apply app₁ der
    | apply app₂ truth
    | apply H.dp_drops
    | apply dp_bit
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_not
    | apply dp_eq
    | apply dp_lt
    | apply dp_all
    | apply dp_ex
    | apply dt_pair
    | apply dt_var
    | apply dt_const

private theorem trueDef {n : Nat} : DP (M := M) (n := n) (fun _ => True) := by
  have d := dp_eq (n := n) (dt_const (num 0 : M)) (dt_const (num 0 : M))
  simpa using d

private def valueInv : PAInd.Inv M where
  term := fun _ _ _ _ _ => True
  matrix := MatrixValue
  block := fun _ _ _ _ => True
  answer := fun _ _ => True

private theorem valueDefined : Defined (valueInv (M := M)) where
  term := trueDef
  matrix := valueDef
  block := trueDef
  answer := trueDef

private def ValueChecked (x : M) : Prop := Derived program x ∧ Good valueInv x

private theorem valueCheckedDef : Definable (ValueChecked (M := M)) :=
  dp_and (derivedDef program) valueDefined.good

private theorem valueRules (c : B.Internal.Clause) (hc : c ∈ program) :
    Stable (ValueChecked (M := M)) c := by
  intro γ l r
  have head := derivedStep c hc γ l.1 r.1
  refine ⟨head,?_⟩
  rcases List.mem_append.mp hc with ht | hf
  · simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals change Fin 10 → M at γ
    all_goals exact (term_iff valueInv _ _ _ _ _).mpr trivial
  · simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals change Fin 10 → M at γ
    · exact (matrix_iff valueInv _ _ _).mpr (primitiveValue head ⟨_,_,rfl⟩)
    · exact (matrix_iff valueInv _ _ _).mpr (primitiveValue head ⟨_,_,rfl⟩)
    · exact (matrix_iff valueInv _ _ _).mpr
        (implicationValue l.1 r.1 ((matrix_iff valueInv _ _ _).mp l.2)
          ((matrix_iff valueInv _ _ _).mp r.2))
    · exact (matrix_iff valueInv _ _ _).mpr
        (conjunctionValue l.1 r.1 ((matrix_iff valueInv _ _ _).mp l.2)
          ((matrix_iff valueInv _ _ _).mp r.2))
    · exact (matrix_iff valueInv _ _ _).mpr (primitiveValue head ⟨_,_,rfl⟩)
    · exact (matrix_iff valueInv _ _ _).mpr (primitiveValue head ⟨_,_,rfl⟩)
    · exact (matrix_iff valueInv _ _ _).mpr (primitiveValue head ⟨_,_,rfl⟩)
    · exact (block_iff valueInv _ _ _ _).mpr trivial
    · exact (block_iff valueInv _ _ _ _).mpr trivial
    · exact (answer_iff valueInv _ _).mpr trivial

private theorem valueZero : ValueChecked (num 0 : M) :=
  ⟨(satDerived (M := M) Fin.elim0 program (.num 0)).mp
    (sound (B.Internal.Horn.zero program) Fin.elim0),.inl rfl⟩

/-- One table serves every occurrence in the entire internally
translated matrix, including all Boolean intermediate nodes. -/
theorem matrixValue {c d p a n t : M}
    (h : Derived program (matrixRow c d p)) (drops : Drops a d (num 0))
    (laws : H6.Free.Laws n t) (leafValues : LeafValues d a n t) (bound : lt p n) :
    bit t p ↔ Holds c a := by
  have all : ValueChecked (matrixRow c d p) :=
    horn valueCheckedDef valueZero valueRules (ext (matrixRow c d p) Fin.elim0) (.var 0) h
  exact ((matrix_iff valueInv c d p).mp all.2) a drops n t laws leafValues bound

#print axioms conjunctionLaws
#print axioms matrixValue
end LTF.SUPPLY.Output
