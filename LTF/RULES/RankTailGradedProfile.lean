import LTF.RULES.RankTailSeedProfile

/-! Graded profiles of one actual stable response. A key is observed
only when a strict lower leaf has an actual representative in a rank
window. The original fixed signed seed and response family are retained. -/
namespace LTF.RULES.RankTail.GradedProfile
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → Prop}
variable {h r p s plan top bottom bound z out table q window c e key : M}
variable {n start seed root rootEnv chosen : M}

def Observed (h plan top key : M) :=
  ∃ q window c e, lt q top ∧ Lookup plan q window ∧
    RankSlice.Family q c ∧ Free.Leaf c ∧
    Assignment.Admissible (names h) e ∧
    lt (pair c e) window ∧ Key.Graph (num 0) e c key

theorem observedDefined (h plan top : M) :
    Definable (Observed h plan top (M := M)) := by
  unfold Definable Observed Free.Leaf atom
  repeat' first
    | apply lowerFamilyDef
    | apply SelfInner.admittedDef
    | apply Assignment.dpLookup
    | apply app₄ Key.defGraph
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_ex

/-- Being observed supplies a genuine higher window, rather than
merely a bound on the numerical key code. -/
theorem Observed.above (seen : Observed h plan top key)
    (formed : WF root) (rank : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root key) :
    ∃ q window c e, lt r q ∧ lt q top ∧ Lookup plan q window ∧
      WF c ∧ Free.Leaf c ∧ Assignment.Admissible (names h) e ∧
      lt (pair c e) window ∧ Key.Graph (num 0) e c key := by
  obtain ⟨q,window,c,e,inside,lookup,⟨wf,t,atRank,lower⟩,leaf,typed,point,graph⟩ := seen
  have equal := Key.measureCoincide formed origin graph rank atRank
  exact ⟨q,window,c,e,equal.symm ▸ lower,inside,lookup,wf,leaf,typed,point,graph⟩

theorem hullUniform : Definable₂ (RankBoolean.Hull (M := M)) := by
  unfold Definable₂ RankBoolean.Hull RankBoolean.Closed RankBoolean.Rule
    Choice.negCode atom
  repeat' first
    | apply lowerFamilyDef
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem profileDefined (h plan top : M) :
    Definable₂ (fun z table : M =>
      FinitePrefixTests.GradedAgrees (Coded.Terminal z) h plan top table) := by
  unfold Definable₂ FinitePrefixTests.GradedAgrees
  repeat' first
    | apply app₂ hullUniform
    | apply app₃ Coded.readUniform
    | apply SelfInner.admittedDef
    | apply Assignment.dpLookup
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

theorem leafRead (predicate : Definable P) (leaf : Free.Leaf c)
    (graph : Key.Graph (num 0) e c key) :
    Truncate.Read P c e ↔ P key :=
  (Truncate.readAt graph).trans
    (BooleanValue.truthLeaf predicate (Key.leaf graph leaf))

/-- Boolean induction stays in the actual point window. -/
theorem hullRead (first : Definable P) (second : Definable Q)
    (leaves : ∀ d, RankBoolean.Hull q d → Free.Leaf d →
      lt (pair d e) window →
        (Truncate.Read P d e ↔ Truncate.Read Q d e))
    (member : RankBoolean.Hull q c) (point : lt (pair c e) window) :
    Truncate.Read P c e ↔ Truncate.Read Q c e := by
  let R := fun c => RankBoolean.Hull q c → lt (pair c e) window →
    (Truncate.Read P c e ↔ Truncate.Read Q c e)
  have defined : Definable R := by
    unfold Definable R
    exact dp_imp (app₁ (RankBoolean.defined q) (dt_var 0))
      (dp_imp (dp_lt (dt_pair (dt_var 0) (dt_const e)) (dt_const window))
        (dp_iff (app₂ (Truncate.defined first) (dt_var 0) (dt_const e))
          (app₂ (Truncate.defined second) (dt_var 0) (dt_const e))))
  suffices R c from this member point
  apply strong_induction_on c defined
  intro c ih member point
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact leaves _ member ⟨a,b,.inl rfl⟩ point
  · exact leaves _ member ⟨a,b,.inr (.inl rfl)⟩ point
  · have small := MultiArchiveMax.pointSmall (.inl (Choice.negSmall a)) point
    exact (Truncate.negation first a e).trans
      ((not_congr (ih a (Choice.negSmall a) (RankBoolean.negative member) small)).trans
        (Truncate.negation second a e).symm)
  · have children := RankBoolean.implication member
    have leftPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.leftSmall 3 a b)) point
    have rightPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.rightSmall 3 a b)) point
    exact (Truncate.implication first a b e).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) children.1 leftPoint)
        (ih b (Choice.rightSmall 3 a b) children.2 rightPoint)).trans
        (Truncate.implication second a b e).symm)
  · exact leaves _ member ⟨a,b,.inr (.inr rfl)⟩ point

theorem observedAgreement (first : Definable P) (second : Definable Q)
    (agree : ∀ key, Observed h plan top key → (P key ↔ Q key))
    (inside : lt q top) (lookup : Lookup plan q window)
    (member : RankBoolean.Hull q c)
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair c e) window) :
    Truncate.Read P c e ↔ Truncate.Read Q c e := by
  apply hullRead first second ?_ member point
  intro d lower leaf small
  obtain ⟨key,graph⟩ := Key.total e d (num 0)
  have seen : Observed h plan top key :=
    ⟨q,window,d,e,inside,lookup,RankBoolean.leafFamily lower leaf,
      leaf,typed,small,graph⟩
  exact (leafRead first leaf graph).trans
    ((agree key seen).trans (leafRead second leaf graph).symm)


/-- Whole lower-major rules use only leaves below the comparison
boundary, independently of their raw formula-code size. -/
theorem windowBelow {j level : M}
    (agree : ∀ c e, RankBoolean.Hull level c →
      (Truncate.Read P c e ↔ Truncate.Read Q c e))
    (lower : lt j level) :
    MajorWindow.Valid P h plan j ↔ MajorWindow.Valid Q h plan j := by
  have move {U V : M → Prop}
      (same : ∀ c e, RankBoolean.Hull level c →
        (Truncate.Read U c e ↔ Truncate.Read V c e))
      (old : MajorWindow.Valid U h plan j) :
      MajorWindow.Valid V h plan j := by
    intro c e window lookup point typed
    have before := old c e window lookup point typed
    refine ⟨?_,?_,?_⟩
    · intro x y a d shape wf safe sub rank
      subst c
      obtain ⟨t,degree⟩ := KeyDegree.total d
      have head : RankBoolean.Hull level (atom 4 x a) :=
        RankBoolean.base ⟨RawTree.wfAllIntro x wf,j,rank,lower⟩
      have tail : RankBoolean.Hull level d :=
        RankBoolean.base ⟨RawTree.substWF wf sub,t,degree,
          lt_trans (KeyDegree.substitutedBelow wf safe sub rank degree) lower⟩
      exact (same _ e (RankBoolean.imply head tail)).mp
        (before.1 x y a d rfl wf safe sub rank)
    · intro i a b shape wa wb absent rank
      subst c
      have head : RankBoolean.Hull level (atom 4 i (atom 3 a b)) :=
        RankBoolean.base
          ⟨RawTree.wfAllIntro i (RawTree.wfImpIntro wa wb),j,rank,lower⟩
      have tail : RankBoolean.Hull level (atom 3 a (atom 4 i b)) :=
        DistRank.consequentBelow wa wb rank (le_of_lt lower)
      exact (same _ e (RankBoolean.imply head tail)).mp
        (before.2.1 i a b rfl wa wb absent rank)
    · intro i a shape wf rank yes
      subst c
      obtain ⟨t,degree⟩ := KeyDegree.total a
      have head : RankBoolean.Hull level (atom 4 i a) :=
        RankBoolean.base ⟨RawTree.wfAllIntro i wf,j,rank,lower⟩
      have tail : RankBoolean.Hull level a :=
        RankBoolean.base ⟨wf,t,degree,
          lt_trans (KeyDegree.forallBody wf rank degree) lower⟩
      exact (same a e tail).mp
        (before.2.2 i a rfl wf rank ((same _ e head).mpr yes))
  exact ⟨move agree,move (fun c e member => (agree c e member).symm)⟩

def Candidate (h r p s plan bottom bound z : M) :=
  Coded.Candidate h p s plan (S r) bound z ∧
    ∃ table, ExtendibleTables.Extendible
      (AtomicResponses.Family h r p s) bottom table ∧
      FinitePrefixTests.GradedAgrees (Coded.Terminal z) h plan (S r) table

theorem candidateDefined (h r p s plan bottom bound : M) :
    Definable (Candidate h r p s plan bottom bound (M := M)) := by
  unfold Definable Candidate
  apply dp_and (app₁ (Coded.candidateDefined h p s plan (S r) bound) (dt_var 0))
  apply dp_ex
  exact dp_and
    (app₂ (ExtendibleTables.defined (AtomicResponses.familyDefined h r p s))
      (dt_const bottom) (dt_var 0))
    (app₂ (profileDefined h plan (S r)) (dt_var 1) (dt_var 0))

theorem Candidate.ofProfile
    (old : SeedProfile.Candidate h r p s plan bottom bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom) :
    Candidate h r p s plan bottom bound z := by
  obtain ⟨table,stable,matching⟩ := old.2
  exact ⟨old.1,table,stable,matching.graded built within first⟩

theorem inhabited
    (live : Live h p s)
    (lowerJoint : ∀ q, lt q (S r) → Joint h q)
    (large : le (num 16) r)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound) :
    ∃ z, Candidate h r p s plan bottom bound z := by
  obtain ⟨z,old⟩ := SeedProfile.inhabited live lowerJoint large built within first keys
  exact ⟨z,Candidate.ofProfile old built within first⟩

/-- Recoding changes no source signs or graded observation; its
witness is the very same extendible actual-response prefix. -/
theorem Candidate.recode (old : Candidate h r p s plan bottom bound z)
    (predicate : Definable Q)
    (ordinary : ∀ key, ¬ Truncate.Universal key →
      (Q key ↔ Coded.AtomicTruth key))
    (bounded : ∀ key, Truncate.Universal key → Q key → lt key bound)
    (positive : ∀ key, Windows.Source h p plan (S r) key → Q key)
    (negative : ∀ key, Windows.Source h s plan (S r) key → ¬ Q key)
    (agree : ∀ key, Observed h plan (S r) key →
      (Q key ↔ Coded.Terminal z key)) :
    ∃ out, Candidate h r p s plan bottom bound out ∧
      ∀ key, Coded.Terminal out key ↔ Q key := by
  obtain ⟨out,member,reads⟩ := Coded.recode
    (h := h) (p := p) (s := s) (plan := plan) (top := S r) (bound := bound)
    predicate ordinary bounded positive negative
  obtain ⟨table,stable,profile⟩ := old.2
  have same : Coded.Terminal out = Q := funext fun key => propext (reads key)
  refine ⟨out,⟨member,table,stable,?_⟩,reads⟩
  intro q window c e inside lookup hull typed point
  rw [same]
  exact (observedAgreement predicate (Coded.terminalDefined z) agree
    inside lookup hull typed point).trans
      (profile q window c e inside lookup hull typed point)

/-- The realization can be chosen to be an actual member. All
graded equations still refer to that single table. -/
theorem Candidate.realized (old : Candidate h r p s plan bottom bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom) :
    ∃ table, AtomicResponses.Family h r p s bottom table ∧
      FinitePrefixTests.GradedAgrees (Coded.Terminal z) h plan (S r) table := by
  obtain ⟨table,stable,profile⟩ := old.2
  obtain ⟨fresh,actual,history⟩ := stable bottom (le_refl bottom)
  refine ⟨fresh,actual,?_⟩
  intro q window c e inside lookup hull typed point
  have small := lt_of_lt_of_le point
    (built.belowFirst (le_trans (le_of_lt inside) within) lookup first)
  exact (profile q window c e inside lookup hull typed point).trans
    (history (pair c e) small)

def Best (h r p s plan bottom bound z : M) :=
  FinitePreference.Ranked (Candidate h r p s plan bottom bound)
    (Coded.Observation h plan) (S bound) (S r) z

theorem choose (member : Candidate h r p s plan bottom bound z) :
    ∃ out, Best h r p s plan bottom bound out :=
  FinitePreference.maximizeRanked
    (candidateDefined h r p s plan bottom bound)
    (Coded.observationDefined h plan) ⟨z,member⟩ (S bound) (S r)

#print axioms observedDefined
#print axioms profileDefined
#print axioms observedAgreement
#print axioms inhabited
#print axioms Candidate.recode
#print axioms Candidate.realized
#print axioms choose
end LTF.RULES.RankTail.GradedProfile
