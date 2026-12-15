import LTF.RULES.RankTailResponsePrefixes
import LTF.RULES.RankTailAtomicResponses
import LTF.RULES.RankTailCodedObservations
import LTF.RULES.FinitePreference

/-! Internal finite maximization over genuinely extendible actual
response prefixes. The class is inhabited from the strict Joint input;
preservation of this class by a critical patch is not assumed. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS prefixCut t u levels columns q key c e : M}

def Candidate (h r seedP seedS prefixCut t : M) :=
  lt t (pow (num 2) prefixCut) ∧
    ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) prefixCut t

theorem candidateDefined (h r seedP seedS prefixCut : M) :
    Definable (Candidate h r seedP seedS prefixCut) := by
  unfold Definable Candidate
  exact dp_and (dp_lt (dt_var 0) (dt_const (pow (num 2) prefixCut)))
    (app₂ (ExtendibleTables.defined (AtomicResponses.familyDefined h r seedP seedS))
      (dt_const prefixCut) (dt_var 0))

def Valued (h prefixCut t key : M) :=
  ∃ c e, WF c ∧ Assignment.Admissible (names h) e ∧
    lt (pair c e) prefixCut ∧ Key.Graph (num 0) e c key ∧ mark t c e

theorem valuedDefined (h prefixCut : M) : Definable₂ (Valued h prefixCut) := by
  unfold Definable₂ Valued
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_ex

theorem valuedAt
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) prefixCut t)
    (formed : WF c) (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) prefixCut)
    (graph : Key.Graph (num 0) e c key) :
    Valued h prefixCut t key ↔ mark t c e := by
  constructor
  · rintro ⟨d,f,wf,typed,point,other,hit⟩
    obtain ⟨later,fresh,p,s,a,b,_,above,_,_,_,_,table,matching,_⟩ :=
      continueAt stable prefixCut
    have yes := (matching (pair d f) point).mp hit
    have same := table.2 d f c e key
      (lt_of_lt_of_le point above) (lt_of_lt_of_le small above)
      wf formed typed admitted other graph
    exact (matching (pair c e) small).mpr (same.mp yes)
  · exact fun hit => ⟨c,e,formed,admitted,small,graph,hit⟩

def Observation (h prefixCut t index : M) :=
  ∃ q key, index = pair q key ∧ Coded.UniversalAt q key ∧ Valued h prefixCut t key

theorem observationDefined (h prefixCut : M) : Definable₂ (Observation h prefixCut) := by
  unfold Definable₂ Observation
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_eq (dt_var 3) (dt_pair (dt_var 1) (dt_var 0)))
    (dp_and (app₂ Coded.universalAtDefined (dt_var 1) (dt_var 0))
      (app₂ (valuedDefined h prefixCut) (dt_var 2) (dt_var 0)))

theorem observationAtPair :
    Observation h prefixCut t (pair q key) ↔
      Coded.UniversalAt q key ∧ Valued h prefixCut t key := by
  constructor
  · rintro ⟨a,b,equal,degree,value⟩
    obtain ⟨sameRank,sameKey⟩ := pair_inj equal
    simpa only [sameRank,sameKey] using (And.intro degree value)
  · exact fun yes => ⟨q,key,rfl,yes⟩

def Best (h r seedP seedS prefixCut columns levels t : M) :=
  FinitePreference.Ranked (Candidate h r seedP seedS prefixCut)
    (Observation h prefixCut) columns levels t

theorem choose (seed : Live h seedP seedS) (joint : Joint h r)
    (large : le (num 16) r) (prefixCut columns levels : M) :
    ∃ t, Best h r seedP seedS prefixCut columns levels t := by
  obtain ⟨t,bounded,stable⟩ := AtomicResponses.boundedPrefix seed joint large prefixCut
  exact FinitePreference.maximizeRanked
    (candidateDefined h r seedP seedS prefixCut) (observationDefined h prefixCut)
    ⟨t,bounded,stable⟩ columns levels

theorem Best.atomicStable (best : Best h r seedP seedS prefixCut columns levels t) :
    ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) prefixCut t := best.1.2

theorem Best.stable (best : Best h r seedP seedS prefixCut columns levels t) :
    ExtendibleTables.Extendible (Family h r seedP seedS) prefixCut t :=
  AtomicResponses.toResponse best.atomicStable

theorem Best.atoms (best : Best h r seedP seedS prefixCut columns levels t) :
    AtomicResponses.AtomicTable h prefixCut t :=
  AtomicResponses.prefixAtoms best.atomicStable

/-- All lower-degree values and all old true values at this degree
are retained. The competing prefixCut must itself actually be extendible. -/
theorem Best.noRaise
    (best : Best h r seedP seedS prefixCut columns levels t)
    (candidate : Candidate h r seedP seedS prefixCut u)
    (lower : lt q levels) (small : lt key columns)
    (degree : Coded.UniversalAt q key)
    (earlier : ∀ a b, lt a q → lt b columns → Coded.UniversalAt a b →
      (Valued h prefixCut t b ↔ Valued h prefixCut u b))
    (keep : ∀ b, lt b columns → Coded.UniversalAt q b →
      Valued h prefixCut t b → Valued h prefixCut u b)
    (old : ¬ Valued h prefixCut t key)
    (fresh : Valued h prefixCut u key) : False := by
  have lowerRows : ∀ a b, lt a q → lt b columns →
      (Observation h prefixCut t (pair a b) ↔ Observation h prefixCut u (pair a b)) := by
    intro a b low bounded
    rw [observationAtPair,observationAtPair]
    constructor
    · exact fun yes => ⟨yes.1,(earlier a b low bounded yes.1).mp yes.2⟩
    · exact fun yes => ⟨yes.1,(earlier a b low bounded yes.1).mpr yes.2⟩
  have same := FinitePreference.Ranked.monotoneRow (observationDefined h prefixCut)
    best candidate lower lowerRows (by
      intro b bounded yes
      obtain ⟨atDegree,value⟩ := observationAtPair.mp yes
      exact observationAtPair.mpr ⟨atDegree,keep b bounded atDegree value⟩)
    key small
  exact old (observationAtPair.mp
    (same.mpr (observationAtPair.mpr ⟨degree,fresh⟩))).2

#print axioms candidateDefined
#print axioms valuedAt
#print axioms choose
#print axioms Best.noRaise
end LTF.RULES.RankTail.ResponsePrefixes
