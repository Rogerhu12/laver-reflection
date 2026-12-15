import LTF.RULES.RankTailImageHistory
import LTF.RULES.RankTailPlainBatch

/-! Uniform finite Boolean readings and their actual prefix locality.
A fixed pointwise transformation of terminal keys depends only on
the original Boolean leaf values in the same query prefix. -/
namespace LTF.RULES.RankTail.EvaluationImage
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {T : M → M → Prop}
variable {h z w k c e old fresh q chosen batch : M}

theorem terminalAt (defined : Definable₂ T) (z : M) :
    Definable (T z) := by
  unfold Definable
  exact app₂ defined (dt_const z) (dt_var 0)

private theorem lawsDefined : Definable₂ (Free.Laws (M := M)) := by
  unfold Definable₂ Free.Laws negCode atom
  repeat' first
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

private theorem tableUniform (defined : Definable₂ T) :
    Definable₃ (fun z k t : M => BooleanValue.Table (T z) k t) := by
  unfold Definable₃ BooleanValue.Table
  apply dp_and (app₂ lawsDefined (dt_var 1) (dt_var 2))
  apply dp_all
  exact dp_imp (dp_lt (dt_var 0) (dt_var 2))
    (dp_imp (app₁ BooleanValue.terminalDef (dt_var 0))
      (dp_iff (dp_bit (dt_var 3) (dt_var 0))
        (app₂ defined (dt_var 1) (dt_var 0))))

theorem readUniform (defined : Definable₂ T) :
    Definable₃ (fun z c e : M => Truncate.Read (T z) c e) := by
  unfold Definable₃ Truncate.Read BooleanValue.Truth
  apply dp_ex
  apply dp_and
  · exact app₄ Key.defGraph (dt_const (num 0))
      (dt_var 3) (dt_var 2) (dt_var 0)
  · apply dp_ex
    exact dp_and
      (app₃ (tableUniform defined) (dt_var 2)
        (dt_add (dt_var 1) (dt_const (num 1))) (dt_var 0))
      (dp_bit (dt_var 0) (dt_var 1))

theorem readAgreement (defined : Definable₂ T)
    (respect : ∀ z w key, (Coded.Terminal z key ↔ Coded.Terminal w key) →
      (T z key ↔ T w key))
    (agree : ∀ d, WF d → Free.Leaf d → lt (pair d e) k →
      (Truncate.Read (Coded.Terminal z) d e ↔
        Truncate.Read (Coded.Terminal w) d e))
    (formed : WF c) (small : lt (pair c e) k) :
    Truncate.Read (T z) c e ↔ Truncate.Read (T w) c e := by
  have leftDP := terminalAt defined z
  have rightDP := terminalAt defined w
  let R := fun c => WF c → lt (pair c e) k →
    (Truncate.Read (T z) c e ↔ Truncate.Read (T w) c e)
  have dp : Definable R := by
    unfold Definable R
    apply dp_imp (app₁ NormImages.wfDefined (dt_var 0))
    apply dp_imp (dp_lt (dt_pair (dt_var 0) (dt_const e)) (dt_const k))
    exact dp_iff
      (app₂ (Truncate.defined leftDP) (dt_var 0) (dt_const e))
      (app₂ (Truncate.defined rightDP) (dt_var 0) (dt_const e))
  suffices R c from this formed small
  apply strong_induction_on c dp
  intro c ih wf bounded
  have atLeaf (leaf : Free.Leaf c) :
      Truncate.Read (T z) c e ↔ Truncate.Read (T w) c e := by
    obtain ⟨key,graph⟩ := Key.total e c (num 0)
    have keyLeaf := Key.leaf graph leaf
    have same : Coded.Terminal z key ↔ Coded.Terminal w key :=
      (Coded.readLeaf (z := z) leaf graph).symm.trans
        ((agree c wf leaf bounded).trans (Coded.readLeaf (z := w) leaf graph))
    exact (Truncate.readAt graph).trans
      ((BooleanValue.truthLeaf leftDP keyLeaf).trans
        ((respect z w key same).trans
          ((BooleanValue.truthLeaf rightDP keyLeaf).symm.trans
            (Truncate.readAt graph).symm)))
  obtain ⟨a,b,kind⟩ := RawTree.wfCases wf
  rcases kind with rfl | rfl | ⟨rfl,wa⟩ | ⟨rfl,wa,wb⟩ | ⟨rfl,wa⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · have point := MultiArchiveMax.pointSmall (.inl (Choice.negSmall a)) bounded
    exact (Truncate.negation leftDP a e).trans
      ((not_congr (ih a (Choice.negSmall a) wa point)).trans
        (Truncate.negation rightDP a e).symm)
  · have leftPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.leftSmall 3 a b)) bounded
    have rightPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.rightSmall 3 a b)) bounded
    exact (Truncate.implication leftDP a b e).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) wa leftPoint)
        (ih b (Choice.rightSmall 3 a b) wb rightPoint)).trans
        (Truncate.implication rightDP a b e).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

/-- The two original readings are tied to the same literal prefix.
No relation between unrelated encodings is used. -/
theorem agreement (defined : Definable₂ T)
    (respect : ∀ z w key, (Coded.Terminal z key ↔ Coded.Terminal w key) →
      (T z key ↔ T w key))
    (matching : ExtendibleTables.Prefix k old fresh)
    (oldRead : Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e)
      z k old)
    (newRead : Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e)
      w k fresh)
    (formed : WF c) (typed : Assignment.Admissible (names h) e)
    (small : lt (pair c e) k) :
    Truncate.Read (T z) c e ↔ Truncate.Read (T w) c e := by
  apply readAgreement defined respect ?_ formed small
  intro d wf _ point
  exact (oldRead d e wf typed point).trans
    ((matching (pair d e) point).trans (newRead d e wf typed point).symm)

/-- Exactness at an entire image prefix transfers along an actual
original prefix continuation. Its nonsemantic bits can then be kept
literally by encodeAfter. -/
theorem transportExact (defined : Definable₂ T)
    (respect : ∀ z w key, (Coded.Terminal z key ↔ Coded.Terminal w key) →
      (T z key ↔ T w key))
    (matching : ExtendibleTables.Prefix k old fresh)
    (oldRead : Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e)
      z k old)
    (newRead : Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e)
      w k fresh)
    {output : M}
    (history : Exact h (fun z c e => Truncate.Read (T z) c e) z k output) :
    Exact h (fun z c e => Truncate.Read (T z) c e) w k output := by
  intro c e wf typed point
  exact (agreement defined respect matching oldRead newRead wf typed point).symm.trans
    (history c e wf typed point)

theorem patchTerminalUniform (q chosen : M) :
    Definable₂ (fun z key : M => Patch.Terminal (Coded.Terminal z) q chosen key) := by
  unfold Definable₂ Patch.Terminal
  exact dp_or
    (dp_and (app₂ Coded.terminalUniform (dt_var 0) (dt_var 1))
      (dp_or (dp_not (app₁ Patch.universalDefined (dt_var 1)))
        (app₂ Patch.lowDefined (dt_const q) (dt_var 1))))
    (dp_eq (dt_var 1) (dt_const chosen))

theorem plainTerminalUniform (q batch : M) :
    Definable₂ (fun z key : M => PlainBatch.Terminal (Coded.Terminal z) q batch key) := by
  unfold Definable₂ PlainBatch.Terminal
  exact dp_or
    (dp_and (app₂ Coded.terminalUniform (dt_var 0) (dt_var 1))
      (dp_or (dp_not (app₁ Patch.universalDefined (dt_var 1)))
        (app₂ Patch.lowDefined (dt_const q) (dt_var 1))))
    (dp_bit (dt_const batch) (dt_var 1))

theorem patchReadUniform (q chosen : M) :
    Definable₃ (fun z c e : M =>
      Truncate.Read (Patch.Terminal (Coded.Terminal z) q chosen) c e) :=
  readUniform (patchTerminalUniform q chosen)

theorem plainReadUniform (q batch : M) :
    Definable₃ (fun z c e : M =>
      Truncate.Read (PlainBatch.Terminal (Coded.Terminal z) q batch) c e) :=
  readUniform (plainTerminalUniform q batch)

theorem plainAgreement (q batch : M)
    (matching : ExtendibleTables.Prefix k old fresh)
    (oldRead : Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e)
      z k old)
    (newRead : Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e)
      w k fresh)
    (formed : WF c) (typed : Assignment.Admissible (names h) e)
    (small : lt (pair c e) k) :
    Truncate.Read (PlainBatch.Terminal (Coded.Terminal z) q batch) c e ↔
      Truncate.Read (PlainBatch.Terminal (Coded.Terminal w) q batch) c e := by
  apply agreement (plainTerminalUniform q batch) ?_
    matching oldRead newRead formed typed small
  intro z w key same
  exact or_congr (and_congr same Iff.rfl) Iff.rfl

theorem plainTransport (q batch : M)
    (matching : ExtendibleTables.Prefix k old fresh)
    (oldRead : Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e)
      z k old)
    (newRead : Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e)
      w k fresh)
    {output : M}
    (history : Exact h (fun z c e =>
      Truncate.Read (PlainBatch.Terminal (Coded.Terminal z) q batch) c e)
      z k output) :
    Exact h (fun z c e =>
      Truncate.Read (PlainBatch.Terminal (Coded.Terminal z) q batch) c e)
      w k output := by
  apply transportExact (plainTerminalUniform q batch) ?_
    matching oldRead newRead history
  intro z w key same
  exact or_congr (and_congr same Iff.rfl) Iff.rfl

#print axioms readUniform
#print axioms readAgreement
#print axioms transportExact
#print axioms plainReadUniform
#print axioms plainTransport
end LTF.RULES.RankTail.EvaluationImage
