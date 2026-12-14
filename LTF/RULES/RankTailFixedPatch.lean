import LTF.RULES.RankTailBatchPatch
import LTF.RULES.RankTailResponseTruth

/-! Once the protected sources and the raised batch are fixed, every
patched Boolean condition in an old prefix is preserved by all later
encodings of that prefix. This does not identify the patched condition
with a true bit of the unmodified prefix. -/
namespace LTF.RULES.RankTail.FixedPatch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open BatchPatch (Terminal terminalDefined)
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → Prop}
variable {h p plan top r batch k c e t fresh : M}

theorem readAgreement
    (first : Definable P) (second : Definable Q)
    (agree : ∀ d, WF d → Free.Leaf d → lt (pair d e) k →
      (Patch.Read P d e ↔ Patch.Read Q d e))
    (formed : WF c) (small : lt (pair c e) k) :
    Patch.Read (Terminal P h p plan top r batch) c e ↔
      Patch.Read (Terminal Q h p plan top r batch) c e := by
  let Left := Terminal P h p plan top r batch
  let Right := Terminal Q h p plan top r batch
  have leftDP : Definable Left := terminalDefined first h p plan top r batch
  have rightDP : Definable Right := terminalDefined second h p plan top r batch
  let R := fun c => WF c → lt (pair c e) k →
    (Patch.Read Left c e ↔ Patch.Read Right c e)
  have dp : Definable R := by
    unfold Definable R
    apply dp_imp (app₁ NormImages.wfDefined (dt_var 0))
    apply dp_imp (dp_lt (dt_pair (dt_var 0) (dt_const e)) (dt_const k))
    exact dp_iff
      (app₂ (Patch.defined leftDP) (dt_var 0) (dt_const e))
      (app₂ (Patch.defined rightDP) (dt_var 0) (dt_const e))
  suffices R c from this formed small
  apply strong_induction_on c dp
  intro c ih wf bounded
  have atLeaf (leaf : Free.Leaf c) :
      Patch.Read Left c e ↔ Patch.Read Right c e := by
    obtain ⟨key,graph⟩ := Key.total e c (num 0)
    have keyLeaf := Key.leaf graph leaf
    have firstRead : Patch.Read P c e ↔ P key :=
      (Patch.readAt graph).trans (BooleanValue.truthLeaf first keyLeaf)
    have secondRead : Patch.Read Q c e ↔ Q key :=
      (Patch.readAt graph).trans (BooleanValue.truthLeaf second keyLeaf)
    have same : P key ↔ Q key :=
      firstRead.symm.trans ((agree c wf leaf bounded).trans secondRead)
    have changed : Left key ↔ Right key :=
      or_congr (and_congr same Iff.rfl) Iff.rfl
    exact (Patch.readAt graph).trans
      ((BooleanValue.truthLeaf leftDP keyLeaf).trans
        (changed.trans ((BooleanValue.truthLeaf rightDP keyLeaf).symm.trans
          (Patch.readAt graph).symm)))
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
    exact (Patch.implication leftDP a b e).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) wa leftPoint)
        (ih b (Choice.rightSmall 3 a b) wb rightPoint)).trans
        (Patch.implication rightDP a b e).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

/-- All Boolean conditions at all WF points of the old prefix are
preserved together. The protection predicate and batch do not change
when the later response Mask or table changes. -/
theorem agreement
    (first : Definable P) (second : Definable Q)
    (matching : ExtendibleTables.Prefix k t fresh)
    (oldRead : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k → (mark t c e ↔ Patch.Read P c e))
    (newRead : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k → (mark fresh c e ↔ Patch.Read Q c e))
    (formed : WF c) (typed : Assignment.Admissible (names h) e)
    (small : lt (pair c e) k) :
    Patch.Read (Terminal P h p plan top r batch) c e ↔
      Patch.Read (Terminal Q h p plan top r batch) c e := by
  apply readAgreement first second ?_ formed small
  intro d wf _ bounded
  exact (oldRead d e wf typed bounded).symm.trans
    ((matching (pair d e) bounded).trans (newRead d e wf typed bounded))

#print axioms readAgreement
#print axioms agreement
end LTF.RULES.RankTail.FixedPatch
