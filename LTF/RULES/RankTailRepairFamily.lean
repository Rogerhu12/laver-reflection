import LTF.RULES.RankTailCofinalBatch
import LTF.RULES.RankTailCoupledFamilies
import LTF.RULES.RankTailFiniteObstruction
import LTF.RULES.RankTailTruncatedJoint

/-! Actual pairs of original and repaired tables. The repaired
table keeps every negative source, all low Boolean readings and the
original priority improvement. Positive sources are the remaining
obligation; they are not included as hidden assumptions. -/
namespace LTF.RULES.RankTail.Repair
open LTF.A.Model LTF.H6
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS batch k columns q chosen old cut input output smaller : M}

def Agreement (h q cut input output : M) :=
  ∀ c e, RankBoolean.Hull q c → Assignment.Admissible (names h) e →
    lt (pair c e) cut → (mark input c e ↔ mark output c e)

theorem agreementDefined (h q : M) : Definable₃ (Agreement h q) := by
  unfold Definable₃ Agreement
  repeat' first
    | apply app₁ (RankBoolean.defined q)
    | apply SelfInner.admittedDef
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

theorem Agreement.restrict (agree : Agreement h q cut input output)
    (below : le smaller cut) : Agreement h q smaller input output :=
  fun c e member typed point => agree c e member typed (lt_of_lt_of_le point below)

def Relation (F : M → M → Prop)
    (h r seedP seedS batch k columns q chosen old cut input output : M) :=
  ∃ actual p s u v,
    le cut actual ∧ le k actual ∧ F actual input ∧
    OwnBatches.AllOwn h batch actual input ∧
    Mask h actual p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v actual input ∧ AtomicResponses.AtomicTable h actual input ∧
    GlobalFiniteTable h (num 0) v actual output ∧ AtomicResponses.AtomicTable h actual output ∧
    Agreement h q actual input output ∧
    ResponsePrefixes.Raises h k columns q chosen old output

theorem relationDefined (defined : Definable₂ F)
    (h r seedP seedS batch k columns q chosen old : M) :
    Definable₃ (Relation F h r seedP seedS batch k columns q chosen old) := by
  unfold Definable₃ Relation Free.Includes le
  repeat' first
    | apply app₂ defined
    | apply app₃ (OwnBatches.allOwnDefined h)
    | apply maskDef h
    | apply sliceDef
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₃ (agreementDefined h q)
    | apply app₁ (ResponsePrefixes.raisesDefined h k columns q chosen old)
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Relation.restrict
    (source : Relation F h r seedP seedS batch k columns q chosen old cut input output)
    (below : le smaller cut) :
    Relation F h r seedP seedS batch k columns q chosen old smaller input output := by
  obtain ⟨actual,p,s,u,v,room,rest⟩ := source
  exact ⟨actual,p,s,u,v,le_trans below room,rest⟩

theorem relationClosed :
    CoupledTables.Closed (Relation F h r seedP seedS batch k columns q chosen old) :=
  fun below source => Relation.restrict source below

theorem Relation.original
    (source : Relation F h r seedP seedS batch k columns q chosen old cut input output)
    (closed : ExtendibleTables.Closed F) : F cut input := by
  obtain ⟨actual,p,s,u,v,room,_,original,_⟩ := source
  exact closed room original

theorem Relation.originalAtomic
    (source : Relation F h r seedP seedS batch k columns q chosen old cut input output) :
    AtomicResponses.Family h r seedP seedS cut input := by
  obtain ⟨actual,p,s,u,v,room,_,_,_,mask,keep,left,right,before,atoms,_⟩ := source
  exact ⟨⟨p,s,u,v,weakenBound mask room,keep,left,right,before.restrict room⟩,
    atoms.restrict room⟩

theorem Relation.commonOwn
    (source : Relation F h r seedP seedS batch k columns q chosen old cut input output)
    (closed : ExtendibleTables.Closed F) :
    OwnBatches.Family h F batch cut input := by
  obtain ⟨actual,p,s,u,v,room,_,original,own,_⟩ := source
  exact ⟨closed room original,OwnBatches.AllOwn.lower own room⟩

theorem Relation.agreement
    (source : Relation F h r seedP seedS batch k columns q chosen old cut input output) :
    Agreement h q cut input output := by
  obtain ⟨actual,p,s,u,v,room,_,_,_,_,_,_,_,_,_,_,_,agree,_⟩ := source
  exact Agreement.restrict agree room

theorem lowerAgreement :
    CoupledTables.LowerAgreement h q
      (Relation F h r seedP seedS batch k columns q chosen old) :=
  fun _ _ _ paired => Relation.agreement paired

theorem Relation.modified
    (source : Relation F h r seedP seedS batch k columns q chosen old cut input output) :
    ∃ v, GlobalFiniteTable h (num 0) v cut output ∧
      AtomicResponses.AtomicTable h cut output := by
  obtain ⟨actual,p,s,u,v,room,_,_,_,_,_,_,_,_,_,after,atoms,_⟩ := source
  exact ⟨v,after.restrict room,atoms.restrict room⟩

theorem Relation.raised
    (source : Relation F h r seedP seedS batch k columns q chosen old cut input output) :
    ResponsePrefixes.Raises h k columns q chosen old output := by
  obtain ⟨actual,p,s,u,v,_,_,_,_,_,_,_,_,_,_,_,_,_,raised⟩ := source
  exact raised

def Family (F : M → M → Prop)
    (h r seedP seedS batch k columns q chosen old cut output : M) :=
  CoupledTables.Image (Relation F h r seedP seedS batch k columns q chosen old)
    cut output

theorem familyDefined (defined : Definable₂ F)
    (h r seedP seedS batch k columns q chosen old : M) :
    Definable₂ (Family F h r seedP seedS batch k columns q chosen old) :=
  CoupledTables.imageDefined
    (relationDefined defined h r seedP seedS batch k columns q chosen old)

theorem familyClosed :
    ExtendibleTables.Closed (Family F h r seedP seedS batch k columns q chosen old) :=
  CoupledTables.imageClosed
    (R := Relation F h r seedP seedS batch k columns q chosen old) relationClosed

#print axioms relationDefined
#print axioms Relation.originalAtomic
#print axioms Relation.commonOwn
#print axioms lowerAgreement
#print axioms Relation.modified
#print axioms familyClosed
end LTF.RULES.RankTail.Repair
