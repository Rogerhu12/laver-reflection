import LTF.RULES.RankTailRepairFamily
import LTF.RULES.RankTailOwnSafety
import LTF.RULES.RankTailBatchRefutationCut
import LTF.RULES.RankTailRefutationCompletion

/-! The repaired relation has actual members. One original table
satisfies the whole batch of own clauses. A uniform budget excludes
negative aliases before that table is chosen, and a real finite
re-encoding supplies the lower rules and the original priority raise. -/
namespace LTF.RULES.RankTail.Repair
open LTF.A.Model LTF.H6
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS batch k columns q chosen old : M}

/-- All original coefficients, including the observation cutoff,
remain fixed. Only the requested finite table cutoff grows. -/
theorem initial
    (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (histories : ∀ cut table, F cut table →
      ExtendibleTables.Prefix k old table)
    (cofinal : OwnBatches.Cofinal h F batch)
    (ranked : BatchPatch.AtRank q batch)
    (chosenIn : bit batch chosen)
    (visible : ResponsePrefixes.Visible h k chosen)
    (within : le q r) (requested : M) :
    ∃ output, Family F h r seedP seedS batch k columns q chosen old requested output := by
  let goal := add k requested
  have prefixRoom : le k goal := le_add_right k requested
  have requestRoom : le requested goal := le_add_left k requested
  obtain ⟨safety,exclude⟩ :=
    OwnResponses.batchNegativeBound (h := h) (r := r) goal
  let stage := add goal safety
  have goalRoom : le goal stage := le_add_right goal safety
  have safetyRoom : le safety stage := le_add_left goal safety
  obtain ⟨input,original,own⟩ := cofinal stage
  obtain ⟨⟨p,s,u,v,source,keep,left,right,before⟩,atoms⟩ :=
    actual stage input original
  have ownGoal := OwnBatches.AllOwn.lower own goalRoom
  have safe := exclude stage p s u v input q batch safetyRoom
    source left right before ranked within
    (OwnBatches.AllOwn.lower own safetyRoom)
  obtain ⟨rawBound,keys⟩ := Key.pointBound goal
  obtain ⟨z,zSmall,_,oldRead⟩ := Coded.encodeAtBound keys
    (before.restrict goalRoom) (atoms.restrict goalRoom).tableAtoms
  let keyBound := add rawBound (S batch)
  have zBound : lt z (pow (num 2) keyBound) :=
    lt_of_lt_of_le zSmall (pow_le_pow_two (le_add_right rawBound (S batch)))
  have batchBound : ∀ key, bit batch key → lt key keyBound := by
    intro key added
    exact lt_of_lt_of_le (lt_trans (Names.bit_lt added) (lt_succ_self batch))
      (le_add_left rawBound (S batch))
  obtain ⟨code,_,record⟩ :=
    FiniteRefutation.recodeBatch zBound ranked batchBound
  have same : Coded.Terminal code =
      PlainBatch.Terminal (Coded.Terminal z) q batch :=
    funext fun key => propext (record key)
  let boundary := add r (S q)
  have rankRoom : le r boundary := le_add_right r (S q)
  have qRoom : lt q boundary :=
    lt_of_lt_of_le (lt_succ_self q) (le_add_left r (S q))
  have laws : Truncate.LowAt (Coded.Terminal code) h boundary goal := by
    intro c e typed point
    rw [same]
    exact GapBatch.laws (boundary := boundary) (Coded.terminalDefined z)
      ranked before typed point goalRoom oldRead ownGoal
  have negativeClosed : RankPersistent.Closed boundary (num 0) v := by
    intro c e hit
    rcases hit with impossible | negative
    · exact (not_lt_zero _ (Names.bit_lt impossible)).elim
    · exact (RankPersistent.closed left right c e (.inr negative)).mono rankRoom
  have signs : ∀ c e, Assignment.Admissible (names h) e →
      lt (pair c e) goal →
      (mark (num 0) c e → Truncate.Read (Coded.Terminal code) c e) ∧
      (mark v c e → ¬ Truncate.Read (Coded.Terminal code) c e) := by
    intro c e typed point
    constructor
    · intro impossible
      exact (not_lt_zero _ (Names.bit_lt impossible)).elim
    · intro negative
      have marked := right.forget negative
      have formed := source.formed (.inr marked)
      have oldNo : ¬ Truncate.Read (Coded.Terminal z) c e := by
        intro yes
        exact (before.asserts typed (lt_of_lt_of_le point goalRoom)).2 negative
          ((oldRead c e formed typed point).mp yes)
      rw [same]
      exact GapBatch.negativeKept (Coded.terminalDefined z) source ranked
        safe marked typed point oldNo
  obtain ⟨output,after,reading,preserved⟩ :=
    Truncate.jointFromLow (Coded.terminalDefined code) (Coded.atomicAt code)
      laws negativeClosed signs
  have outputAtoms : AtomicResponses.AtomicTable h goal output := by
    intro c e shape typed point
    exact (reading c e point).trans (Truncate.codedAtomic code boundary shape)
  have agree : Agreement h q goal input output := by
    intro c e member typed point
    have out := preserved c e point (RankBoolean.mono member (le_of_lt qRoom))
    rw [same] at out
    exact ((out.trans (PlainBatch.lowerRead (Coded.terminalDefined z) ranked member)).trans
      (oldRead c e (RankBoolean.formed member) typed point)).symm
  have initialRead : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k →
      (mark old c e ↔ Truncate.Read (Coded.Terminal z) c e) := by
    intro c e formed typed point
    exact (histories stage input original (pair c e) point).trans
      (oldRead c e formed typed (lt_of_lt_of_le point prefixRoom)).symm
  have raised : ResponsePrefixes.Raises h k columns q chosen old output :=
    FiniteRefutation.RaiseBits.realizes
      (FiniteRefutation.batchRaiseBits (columns := columns) ranked chosenIn initialRead record)
      (ranked chosen chosenIn) visible qRoom
      (fun c e _ _ point => reading c e (lt_of_lt_of_le point prefixRoom))
  refine ⟨output,input,goal,p,s,u,v,requestRoom,prefixRoom,
    closed goalRoom original,ownGoal,weakenBound source goalRoom,keep,left,right,
    before.restrict goalRoom,atoms.restrict goalRoom,after,outputAtoms,agree,raised⟩

/-- Actual nonempty repaired tables yield a genuinely extendible
history of the repaired family. No positive-source validity is claimed. -/
theorem complete
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (histories : ∀ cut table, F cut table →
      ExtendibleTables.Prefix k old table)
    (cofinal : OwnBatches.Cofinal h F batch)
    (ranked : BatchPatch.AtRank q batch)
    (chosenIn : bit batch chosen)
    (visible : ResponsePrefixes.Visible h k chosen)
    (within : le q r) (requested : M) :
    ∃ output, Family F h r seedP seedS batch k columns q chosen old requested output ∧
      ExtendibleTables.Extendible
        (Family F h r seedP seedS batch k columns q chosen old) requested output :=
  ExtendibleTables.complete
    (familyDefined defined h r seedP seedS batch k columns q chosen old)
    (familyClosed (F := F) (h := h) (r := r) (seedP := seedP) (seedS := seedS)
      (batch := batch) (k := k) (columns := columns) (q := q) (chosen := chosen) (old := old))
    (initial closed actual histories cofinal ranked chosenIn visible within) requested

#print axioms initial
#print axioms complete
end LTF.RULES.RankTail.Repair
