import LTF.RULES.RankTailBatchPatch

/-! A simultaneous critical patch with no protected high sources.
It retains the old universal leaves through one degree and raises
exactly the finite batch at that degree. -/
namespace LTF.RULES.RankTail.PlainBatch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {q batch c e key i a degree : M}

def Terminal (P : M → Prop) (q batch key : M) :=
  (P key ∧ (¬ Patch.Universal key ∨ Patch.Low q key)) ∨ bit batch key

theorem terminalDefined (predicate : Definable P) (q batch : M) :
    Definable (Terminal P q batch) := by
  unfold Definable Terminal
  exact dp_or
    (dp_and (app₁ predicate (dt_var 0))
      (dp_or (dp_not (app₁ Patch.universalDefined (dt_var 0)))
        (app₂ Patch.lowDefined (dt_const q) (dt_var 0))))
    (dp_bit (dt_const batch) (dt_var 0))

private theorem noSource (key : M) :
    ¬ Windows.Source (num 0) (num 0) (num 0) (num 0) key := by
  rintro ⟨c,e,degree,window,marked,_⟩
  exact not_lt_zero _ (Names.bit_lt marked)

/-- The previously proved batch comparison applies with an empty
protected source set. No actual high source is kept by this equality. -/
theorem asBatch (P : M → Prop) (q batch : M) :
    Terminal P q batch =
      BatchPatch.Terminal P (num 0) (num 0) (num 0) (num 0) q batch := by
  funext key
  apply propext
  constructor
  · rintro (⟨yes,ordinary | low⟩ | added)
    · exact .inl ⟨yes,.inl ordinary⟩
    · exact .inl ⟨yes,.inr (.inl low)⟩
    · exact .inr added
  · rintro (⟨yes,ordinary | low | source⟩ | added)
    · exact .inl ⟨yes,.inl ordinary⟩
    · exact .inl ⟨yes,.inr low⟩
    · exact (noSource key source).elim
    · exact .inr added

theorem lowerRead (predicate : Definable P) (ranked : BatchPatch.AtRank q batch)
    (member : RankBoolean.Hull q c) :
    Patch.Read (Terminal P q batch) c e ↔ Patch.Read P c e := by
  rw [asBatch]
  exact BatchPatch.lowerRead predicate ranked member

theorem fixedTerminal (predicate : Definable P)
    (ranked : BatchPatch.AtRank q batch)
    (leaf : Free.Leaf key) (ordinary : ¬ Patch.Universal key) :
    BooleanValue.Truth (Terminal P q batch) key ↔ BooleanValue.Truth P key := by
  have same : Terminal P q batch key ↔ P key := by
    constructor
    · rintro (⟨yes,_⟩ | added)
      · exact yes
      · exact (ordinary (ranked key added).1).elim
    · exact fun yes => .inl ⟨yes,.inl ordinary⟩
  exact (BooleanValue.truthLeaf (terminalDefined predicate q batch) leaf).trans
    (same.trans (BooleanValue.truthLeaf predicate leaf).symm)

theorem head (predicate : Definable P) (wf : WF a)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (rank : Degree (atom 4 i a) degree) :
    Patch.Read (Terminal P q batch) (atom 4 i a) e ↔
      (Patch.Read P (atom 4 i a) e ∧ le degree q) ∨ bit batch key := by
  have leaf := Key.leaf graph ⟨i,a,.inr (.inr rfl)⟩
  have old : Patch.Read P (atom 4 i a) e ↔ P key :=
    (Patch.readAt graph).trans (BooleanValue.truthLeaf predicate leaf)
  have kept : (¬ Patch.Universal key ∨ Patch.Low q key) ↔ le degree q := by
    constructor
    · rintro (ordinary | low)
      · exact (ordinary (Patch.universalKey graph)).elim
      · exact (Patch.lowAt (RawTree.wfAllIntro i wf) graph rank).mp low
    · exact fun small => .inr ((Patch.lowAt (RawTree.wfAllIntro i wf) graph rank).mpr small)
  exact ((Patch.readAt graph).trans
    (BooleanValue.truthLeaf (terminalDefined predicate q batch) leaf)).trans
      (or_congr (and_congr old.symm kept) Iff.rfl)

theorem positiveLoss (predicate : Definable P)
    (ranked : BatchPatch.AtRank q batch)
    (wf : WF c) (leaf : Free.Leaf c)
    (old : Patch.Read P c e) (lost : ¬ Patch.Read (Terminal P q batch) c e) :
    ∃ i a degree, c = atom 4 i a ∧ Degree c degree ∧ lt q degree := by
  obtain ⟨i,a,kind⟩ := leaf
  rcases kind with rfl | rfl | rfl
  · obtain ⟨key,graph⟩ := Key.total e (atom 0 i a) (num 0)
    have same := fixedTerminal predicate ranked
      (Key.leaf graph ⟨i,a,.inl rfl⟩) (Patch.equalKeyOrdinary graph)
    exact (lost ((Patch.readAt graph).mpr
      (same.mpr ((Patch.readAt graph).mp old)))).elim
  · obtain ⟨key,graph⟩ := Key.total e (atom 1 i a) (num 0)
    have same := fixedTerminal predicate ranked
      (Key.leaf graph ⟨i,a,.inr (.inl rfl)⟩) (Patch.memberKeyOrdinary graph)
    exact (lost ((Patch.readAt graph).mpr
      (same.mpr ((Patch.readAt graph).mp old)))).elim
  · obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
    obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 i a)
    have high : ¬ le degree q := fun small =>
      lost ((head predicate (NormImages.wfAll wf) graph rank).mpr (.inl ⟨old,small⟩))
    exact ⟨i,a,degree,rfl,rank,
      Classical.byContradiction (fun no => high (le_of_not_lt no))⟩

theorem negativeGain (predicate : Definable P) (leaf : Free.Leaf c)
    (old : ¬ Patch.Read P c e)
    (gained : Patch.Read (Terminal P q batch) c e) :
    ∃ key, Key.Graph (num 0) e c key ∧ bit batch key := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  have yes := (BooleanValue.truthLeaf (terminalDefined predicate q batch)
    (Key.leaf graph leaf)).mp ((Patch.readAt graph).mp gained)
  rcases yes with ⟨before,_⟩ | added
  · exact (old ((Patch.readAt graph).mpr
      ((BooleanValue.truthLeaf predicate (Key.leaf graph leaf)).mpr before))).elim
  · exact ⟨key,graph,added⟩

#print axioms asBatch
#print axioms lowerRead
#print axioms positiveLoss
#print axioms negativeGain
end LTF.RULES.RankTail.PlainBatch
