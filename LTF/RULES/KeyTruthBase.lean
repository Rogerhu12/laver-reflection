import LTF.RULES.KeyMeasure
import LTF.RULES.SelfInnerCounter
import LTF.RULES.BooleanValue

/-! A common Boolean reading uses the actual value key. Its terminal
predicate records genuine positive sources at admissible assignments;
the protected coordinates agree with one fixed ambient assignment. -/
namespace LTF.RULES.KeyTruth
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open Key (Graph Inside)
variable {M : Type} [Ops M] [IsPA M]
variable {h u E e f c d a b r i j x y z e' f' : M}

theorem insideTrans (left : Inside u E e) (right : Inside u e f) : Inside u E f :=
  fun i hidden z => (left i hidden z).trans (right i hidden z)

theorem insideUpdated (same : Inside u e f)
    (left : Assignment.Change e i z e') (right : Assignment.Change f i z f') :
    Inside u e' f' := by
  obtain ⟨v,adds⟩ := Aliases.fresh u i
  exact fun j hidden a => same.updated adds left right j ((adds j).mpr (.inl hidden)) a

theorem insideKept (same : Inside u E f)
    (point : bit u i → Lookup E i z) (change : Assignment.Change f i z f') :
    Inside u E f' := by
  intro j hidden a
  by_cases atName : j = i
  · subst j
    have old := point hidden
    exact ⟨fun read => Diagonal.unique old read ▸ change.1,
      fun read => Diagonal.unique change.1 read ▸ old⟩
  · exact (same j hidden a).trans (SubstitutionEnv.away change atName).symm

def Origin (h u E d : M) :=
  ∃ a f, WF a ∧ Assignment.Admissible (names h) f ∧
    Inside u E f ∧ Graph u f a d ∧
    SelfInner.Positive (names h) (chart selector) a f

theorem originDefined : Definable₄ (Origin (M := M)) := by
  unfold Definable₄ Origin
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₁ NormImages.wfDefined <;> apply dt_var
  apply dp_and
  · apply SelfInner.admittedDef <;> apply dt_var
  apply dp_and
  · unfold Inside
    apply dp_all
    apply dp_imp
    · apply dp_bit <;> apply dt_var
    apply dp_all
    apply dp_iff <;> apply Assignment.dpLookup <;> apply dt_var
  apply dp_and
  · apply app₄ Key.defGraph <;> apply dt_var
  apply SelfInner.positiveDef selector <;> apply dt_var

theorem originDef (h u E : M) : Definable (Origin h u E) := by
  unfold Definable
  apply app₄ originDefined
  · apply dt_const
  · apply dt_const
  · apply dt_const
  · apply dt_var

def Truth (h u E d : M) := BooleanValue.Truth (Origin h u E) d

theorem truthDefined : Definable₄ (Truth (M := M)) := by
  unfold Definable₄ Truth BooleanValue.Truth
  apply dp_ex
  apply dp_and
  · unfold BooleanValue.Table
    apply dp_and
    · unfold Free.Laws Choice.negCode Diagonal.atom S
      repeat' first
        | apply dp_bit
        | apply dt_pair
        | apply dt_add
        | apply dt_var
        | apply dt_const
        | apply dp_eq
        | apply dp_lt
        | apply dp_not
        | apply dp_and
        | apply dp_imp
        | apply dp_iff
        | apply dp_all
    · apply dp_all
      apply dp_imp
      · apply dp_lt
        · apply dt_var
        · unfold S
          apply dt_add
          · apply dt_var
          · apply dt_const
      apply dp_imp
      · apply app₁ BooleanValue.terminalDef <;> apply dt_var
      apply dp_iff
      · apply dp_bit <;> apply dt_var
      · apply app₄ originDefined <;> apply dt_var
  · apply dp_bit <;> apply dt_var

theorem truthLeaf (leaf : Free.Leaf d) : Truth h u E d ↔ Origin h u E d :=
  BooleanValue.truthLeaf (originDef h u E) leaf

theorem truthNeg (d : M) :
    Truth h u E (Choice.negCode d) ↔ ¬ Truth h u E d :=
  BooleanValue.truthNegative (originDef h u E) d

theorem truthImp (c d : M) :
    Truth h u E (atom 3 c d) ↔ (Truth h u E c → Truth h u E d) :=
  BooleanValue.truthImplication (originDef h u E) c d

theorem positiveLeaf (wf : WF a) (admitted : Assignment.Admissible (names h) e)
    (same : Inside u E e) (graph : Graph u e a d) (leaf : Free.Leaf a)
    (yes : SelfInner.Positive (names h) (chart selector) a e) : Truth h u E d :=
  (truthLeaf (Key.leaf graph leaf)).mpr ⟨a,e,wf,admitted,same,graph,yes⟩

theorem equality (admitted : Assignment.Admissible (names h) e)
    (hx : Lookup e i x) (hy : Lookup e j y) :
    (SelfInner.Positive (names h) (chart selector) (atom 0 i j) e ↔ x = y) ∧
    (SelfInner.Negative (names h) (chart selector) (atom 0 i j) e ↔ x ≠ y) := by
  have ordinary := Free.equality (D := names h) (W := chart selector) hx hy
  have yes : x = y → SelfInner.Positive (names h) (chart selector) (atom 0 i j) e :=
    fun eq => SelfInner.fromPositive (ordinary.1.mpr eq)
  have no : x ≠ y → SelfInner.Negative (names h) (chart selector) (atom 0 i j) e :=
    fun ne => SelfInner.fromNegative (ordinary.2.mpr ne)
  exact ⟨⟨fun p => Classical.byContradiction
    (fun n => SelfInner.exclude admitted p (no n)),yes⟩,
    ⟨fun n eq => SelfInner.exclude admitted (yes eq) n,no⟩⟩

theorem membership (admitted : Assignment.Admissible (names h) e)
    (hx : Lookup e i x) (hy : Lookup e j y) :
    (SelfInner.Positive (names h) (chart selector) (atom 1 i j) e ↔ Names.mem x y) ∧
    (SelfInner.Negative (names h) (chart selector) (atom 1 i j) e ↔ ¬ Names.mem x y) := by
  have ordinary := Free.membership (D := names h) (W := chart selector) hx hy
  have yes : Names.mem x y → SelfInner.Positive (names h) (chart selector) (atom 1 i j) e :=
    fun hit => SelfInner.fromPositive (ordinary.1.mpr hit)
  have no : ¬ Names.mem x y → SelfInner.Negative (names h) (chart selector) (atom 1 i j) e :=
    fun miss => SelfInner.fromNegative (ordinary.2.mpr miss)
  exact ⟨⟨fun p => Classical.byContradiction
    (fun n => SelfInner.exclude admitted p (no n)),yes⟩,
    ⟨fun n hit => SelfInner.exclude admitted (yes hit) n,no⟩⟩

def Sound (h r : M) :=
  ∀ u E e a d, WF a → Norm.Graph u (num 0) a r →
    Assignment.Admissible (names h) e → Inside u E e → Graph u e a d →
    (SelfInner.Positive (names h) (chart selector) a e → Truth h u E d) ∧
    (SelfInner.Negative (names h) (chart selector) a e → ¬ Truth h u E d)

theorem soundDefined (h : M) : Definable (Sound h) := by
  unfold Definable Sound
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply app₁ NormImages.wfDefined <;> apply dt_var
  apply dp_imp
  · apply app₄ Norm.defGraph
    · apply dt_var
    · apply dt_const
    · apply dt_var
    · apply dt_var
  apply dp_imp
  · apply SelfInner.admittedDef
    · apply dt_const
    · apply dt_var
  apply dp_imp
  · unfold Inside
    apply dp_all
    apply dp_imp
    · apply dp_bit <;> apply dt_var
    apply dp_all
    apply dp_iff <;> apply Assignment.dpLookup <;> apply dt_var
  apply dp_imp
  · apply app₄ Key.defGraph <;> apply dt_var
  apply dp_and
  · apply dp_imp
    · apply SelfInner.positiveDef selector
      · apply dt_const
      · apply dt_var
      · apply dt_var
    apply app₄ truthDefined
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var
  · apply dp_imp
    · apply SelfInner.negativeDef selector
      · apply dt_const
      · apply dt_var
      · apply dt_var
    apply dp_not
    apply app₄ truthDefined
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var

#print axioms truthDefined
#print axioms equality
#print axioms soundDefined
end LTF.RULES.KeyTruth
