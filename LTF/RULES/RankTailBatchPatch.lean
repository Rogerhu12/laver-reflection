import LTF.RULES.RankTailWindowRecode
import LTF.RULES.RankTailCodedObservations

/-! One finite set of universal keys is raised simultaneously.
All guards are subsequently evaluated in this single new reading.
Only source-sign compatibility and strict lower-hull preservation are
asserted here; no higher logical-row closure is assumed. -/
namespace LTF.RULES.RankTail.BatchPatch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s plan top r batch bound z c e f key : M}

def AtRank (r batch : M) :=
  ∀ key, bit batch key → Coded.UniversalAt r key

def Terminal (P : M → Prop) (h p plan top r batch key : M) :=
  (P key ∧ (¬ Patch.Universal key ∨ Patch.Low r key ∨
    Windows.Source h p plan top key)) ∨ bit batch key

theorem terminalDefined (predicate : Definable P)
    (h p plan top r batch : M) :
    Definable (Terminal P h p plan top r batch) := by
  unfold Definable Terminal
  exact dp_or
    (dp_and (app₁ predicate (dt_var 0))
      (dp_or (dp_not (app₁ Patch.universalDefined (dt_var 0)))
        (dp_or (app₂ Patch.lowDefined (dt_const r) (dt_var 0))
          (app₁ (Windows.sourceDefined h p plan top) (dt_var 0)))))
    (dp_bit (dt_const batch) (dt_var 0))

theorem lowerTruth (predicate : Definable P) (ranked : AtRank r batch)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    BooleanValue.Truth (Terminal P h p plan top r batch) key ↔
      BooleanValue.Truth P key := by
  apply Patch.Protected.hullAgreement
    (terminalDefined predicate h p plan top r batch) predicate
    (r := r) (f := f) (member := member) (graph := graph)
  intro c key family _ graph
  obtain ⟨wf,q,rank,small⟩ := family
  have low : Patch.Low r key := (Patch.lowAt wf graph rank).mpr (.inl small)
  constructor
  · rintro (⟨yes,_⟩ | added)
    · exact yes
    · obtain ⟨_,root,env,formed,origin,degree⟩ := ranked key added
      have same := Key.measureCoincide formed origin graph degree rank
      rw [← same] at small
      exact (lt_irrefl _ small).elim
  · exact fun yes => .inl ⟨yes,.inr (.inl low)⟩

theorem lowerRead (predicate : Definable P) (ranked : AtRank r batch)
    (member : RankBoolean.Hull r c) :
    Patch.Read (Terminal P h p plan top r batch) c f ↔ Patch.Read P c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact (Patch.readAt graph).trans
    ((lowerTruth predicate ranked member graph).trans (Patch.readAt graph).symm)

theorem raised (predicate : Definable P) (leaf : Free.Leaf c)
    (graph : Key.Graph (num 0) e c key) (added : bit batch key) :
    Patch.Read (Terminal P h p plan top r batch) c e :=
  (Patch.readAt graph).mpr
    ((BooleanValue.truthLeaf (terminalDefined predicate h p plan top r batch)
      (Key.leaf graph leaf)).mpr (.inr added))

theorem sourceKept (predicate : Definable P) (leaf : Free.Leaf c)
    (graph : Key.Graph (num 0) e c key)
    (origin : Windows.Source h p plan top key) (old : Patch.Read P c e) :
    Patch.Read (Terminal P h p plan top r batch) c e := by
  have yes := (BooleanValue.truthLeaf predicate (Key.leaf graph leaf)).mp
    ((Patch.readAt graph).mp old)
  exact (Patch.readAt graph).mpr
    ((BooleanValue.truthLeaf (terminalDefined predicate h p plan top r batch)
      (Key.leaf graph leaf)).mpr (.inl ⟨yes,.inr (.inr origin)⟩))

/-- This is a real bounded code in the original candidate family.
The negative-source test is simultaneous over every added key. -/
theorem recode (candidate : Coded.Candidate h p s plan top bound z)
    (ranked : AtRank r batch)
    (bounded : ∀ key, bit batch key → lt key bound)
    (safe : ∀ key, bit batch key → ¬ Windows.Source h s plan top key) :
    ∃ fresh, Coded.Candidate h p s plan top bound fresh ∧
      ∀ key, Coded.Terminal fresh key ↔
        Terminal (Coded.Terminal z) h p plan top r batch key := by
  apply Coded.recode
    (terminalDefined (Coded.terminalDefined z) h p plan top r batch)
  · intro key ordinary
    constructor
    · rintro (⟨old,_⟩ | added)
      · exact (Coded.terminalOrdinary ordinary).mp old
      · exact (ordinary (ranked key added).1).elim
    · exact fun atomic => .inl ⟨.inl atomic,.inl ordinary⟩
  · intro key universal yes
    rcases yes with ⟨old,_⟩ | added
    · rcases old with atomic | ⟨_,hit⟩
      · exact (Coded.atomicNotUniversal atomic universal).elim
      · exact Coded.codeBitBelow candidate.1 hit
    · exact bounded key added
  · exact fun key origin => .inl ⟨candidate.2.1 key origin,.inr (.inr origin)⟩
  · intro key origin
    rintro (⟨old,_⟩ | added)
    · exact candidate.2.2 key origin old
    · exact safe key added origin

theorem recodeIff (candidate : Coded.Candidate h p s plan top bound z)
    (ranked : AtRank r batch)
    (bounded : ∀ key, bit batch key → lt key bound) :
    (∃ fresh, Coded.Candidate h p s plan top bound fresh ∧
      ∀ key, Coded.Terminal fresh key ↔
        Terminal (Coded.Terminal z) h p plan top r batch key) ↔
      ∀ key, bit batch key → ¬ Windows.Source h s plan top key := by
  constructor
  · rintro ⟨fresh,valid,matching⟩ key added negative
    exact valid.2.2 key negative ((matching key).mpr (.inr added))
  · exact recode candidate ranked bounded

#print axioms lowerRead
#print axioms recode
#print axioms recodeIff
end LTF.RULES.RankTail.BatchPatch
