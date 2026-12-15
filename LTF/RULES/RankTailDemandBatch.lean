import LTF.RULES.RankTailBatchPatch
import LTF.RULES.RankTailDemandChoice
import LTF.RULES.RankTailAuxiliaryExclusion
import LTF.RULES.RankTailAtomicResponses

/-! All false demands at one actual least degree are treated together.
Their certificates retain the same old extendible prefix. A single
finite threshold excludes every added key from the negative sources
of one later actual response. New guards are not read in the old table. -/
namespace LTF.RULES.RankTail.ResponseSaturation
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open ResponsePrefixes (Family NoNegativeBelow)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t rows starts closed q batch bound key : M}

def Selected (closed t q key : M) :=
  ∃ i a e, mark closed (atom 4 i a) e ∧
    ¬ mark t (atom 4 i a) e ∧ Degree (atom 4 i a) q ∧
    Key.Graph (num 0) e (atom 4 i a) key

theorem selectedDefined (closed t q : M) : Definable (Selected closed t q) := by
  unfold Definable Selected atom
  repeat' first
    | apply app₂ KeyDegree.defined
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_not
    | apply dp_and
    | apply dp_ex

/-- The finite set is an actual code, including every representation
of every selected key; its key bound precedes all later responses. -/
theorem selectedCode (closed t q : M) :
    ∃ bound batch, lt batch (pow (num 2) bound) ∧
      ∀ key, bit batch key ↔ Selected closed t q key := by
  obtain ⟨bound,keys⟩ := Key.pointBound closed
  obtain ⟨batch,small,records⟩ := Coded.boundedCode
    (selectedDefined closed t q) bound (by
      rintro key ⟨i,a,e,hit,_,_,graph⟩
      exact keys (atom 4 i a) e key (Names.bit_lt hit) graph)
  exact ⟨bound,batch,small,records⟩

theorem selectedAtRank
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    (records : ∀ key, bit batch key ↔ Selected closed t q key) :
    BatchPatch.AtRank q batch := by
  intro key added
  obtain ⟨i,a,e,hit,_,rank,graph⟩ := (records key).mp added
  have good := Good.unpack (healthy _ hit)
  exact ⟨Truncate.universalKey graph,atom 4 i a,e,
    RawTree.wfAllIntro i good.1,graph,rank⟩

/-- Every selected key, not just the first chosen representative, has
all its actual bounded clause consequents true in the same old table. -/
theorem selectedClause
    (selected : LeastFalse closed t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (closure : InternalHorn.Closed (Step h rows k t) starts k closed)
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    (member : Selected closed t selected.degree key)
    {head tail env : M}
    (law : FiniteCut.Clause head tail)
    (row : FiniteCut.At rows head tail env)
    (typed : Assignment.Admissible (names h) env)
    (headSmall : lt (pair head env) k) (tailSmall : lt (pair tail env) k)
    (graph : Key.Graph (num 0) env head key) :
    mark t tail env := by
  obtain ⟨i,a,e,hit,no,rank,origin⟩ := member
  let another : LeastFalse closed t := {
    binder := i, body := a, env := e, degree := selected.degree, key := key
    member := hit, denied := no, rank := rank, graph := origin
    least := selected.least
  }
  exact another.clause stable closure healthy law row typed headSmall tailSmall graph

/-- Simultaneously adding the entire least-degree batch keeps every
one of its instantiation, distribution and self consequents. Each
consequent lies in the strict lower Boolean hull, so this argument also
handles negated or otherwise nonmonotone subformulas literally. -/
theorem batchOwnClauses {P : M → Prop} {positive plan top : M}
    (predicate : Definable P)
    (selected : LeastFalse closed t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (closure : InternalHorn.Closed (Step h rows k t) starts k closed)
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    (records : ∀ key, bit batch key ↔ Selected closed t selected.degree key)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k → (mark t c e ↔ Patch.Read P c e))
    {head tail env : M}
    (law : FiniteCut.Clause head tail)
    (row : FiniteCut.At rows head tail env)
    (typed : Assignment.Admissible (names h) env)
    (headSmall : lt (pair head env) k) (tailSmall : lt (pair tail env) k)
    (graph : Key.Graph (num 0) env head key) (added : bit batch key) :
    Patch.Read (BatchPatch.Terminal P h positive plan top selected.degree batch)
      tail env := by
  have member := (records key).mp added
  have old := selectedClause selected stable closure healthy member
    law row typed headSmall tailSmall graph
  obtain ⟨i,a,e,hit,_,rank,origin⟩ := member
  have good := Good.unpack (healthy _ hit)
  obtain ⟨degree,atHead⟩ := KeyDegree.total head
  have same := Key.measureCoincide (RawTree.wfAllIntro i good.1)
    origin graph rank atHead
  have actual : Degree head selected.degree := same.symm ▸ atHead
  have hull := law.lower actual
  exact (BatchPatch.lowerRead predicate (selectedAtRank healthy records) hull).mpr
    ((matching tail env (RankBoolean.formed hull) typed tailSmall).mp old)

/-- This predicate quantifies over actual representations, so it
cannot silently replace the response Mask by another one. -/
def BatchSafeAt (h r seedP seedS k t limit batch key cut : M) :=
  bit batch key → ∀ fresh p s u v,
    Mask h cut p s → Free.Includes seedP seedS p s →
    RankSlice.Slice p r u → RankSlice.Slice s r v →
    GlobalFiniteTable h u v cut fresh →
    ExtendibleTables.Prefix k t fresh →
    NoNegativeBelow h limit s key

theorem batchSafeDefined (h r seedP seedS k t limit batch : M) :
    Definable₂ (BatchSafeAt h r seedP seedS k t limit batch) := by
  unfold Definable₂ BatchSafeAt Free.Includes NoNegativeBelow atom
  repeat' first
    | apply maskDef h
    | apply sliceDef
    | apply app₄ (tableDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined k)
    | apply SelfInner.admittedDef
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all

/-- Internal finite collection chooses the common budget before the
later Mask and its support codes. All batch keys are excluded from
that same response's negative sources at once. -/
theorem batchSafeBound
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    (records : ∀ key, bit batch key ↔ Selected closed t q key)
    (within : le q r) (limit : M) :
    ∃ bound, ∀ cut, le bound cut → ∀ key,
      BatchSafeAt h r seedP seedS k t limit batch key cut := by
  let Ready := BatchSafeAt h r seedP seedS k t limit batch
  have every (key : M) : Cutoff.Large (Ready key) := by
    by_cases added : bit batch key
    · obtain ⟨i,a,e,hit,_,rank,graph⟩ := (records key).mp added
      have good := Good.unpack (healthy _ hit)
      obtain ⟨bound,ready⟩ :=
        good.2.2.auxiliaryBound good.1 good.2.1 rank within graph limit
      refine ⟨bound,?_⟩
      intro cut later _ fresh p s u v source keep left right table matching
      exact ready cut fresh p s u v (le_of_lt later)
        source keep left right table matching
    · exact ⟨num 0,fun _ _ yes => (added yes).elim⟩
  obtain ⟨threshold,uniform⟩ := Cutoff.collect batch Ready
    (batchSafeDefined h r seedP seedS k t limit batch) every
  refine ⟨S threshold,?_⟩
  intro cut later key added
  exact uniform cut (lt_of_lt_of_le (lt_succ_self threshold) later)
    key (Names.bit_lt added) added

/-- The stronger atomic family supplies one genuine continuation
which has simultaneous safety for the whole finite batch. -/
theorem batchSafeContinuation
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) k t)
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    (records : ∀ key, bit batch key ↔ Selected closed t q key)
    (within : le q r) (limit requested : M) :
    ∃ cut fresh p s u v, le requested cut ∧ le k cut ∧
      Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      GlobalFiniteTable h u v cut fresh ∧
      AtomicResponses.AtomicTable h cut fresh ∧
      ExtendibleTables.Prefix k t fresh ∧
      ExtendibleTables.Extendible
        (AtomicResponses.Family h r seedP seedS) cut fresh ∧
      (∀ key, bit batch key → NoNegativeBelow h limit s key) := by
  obtain ⟨bound,ready⟩ := batchSafeBound healthy records within limit
  obtain ⟨cut,fresh,p,s,u,v,after,above,source,keep,left,right,table,
      atoms,matching,continued⟩ :=
    AtomicResponses.continueAt stable (add requested bound)
  have large : le bound cut := le_trans (le_add_left requested bound) after
  exact ⟨cut,fresh,p,s,u,v,le_trans (le_add_right requested bound) after,above,
    source,keep,left,right,table,atoms,matching,continued,
    fun key added => ready cut large key added fresh p s u v
      source keep left right table matching⟩

/-- At the chosen actual response, the simultaneous source-sign
repair is a real member of the original finite coded family. -/
theorem batchWindowRecode
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    (records : ∀ key, bit batch key ↔ Selected closed t q key)
    {seed n start plan top limit positive negative z : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : le top n) (bottom : Lookup plan (num 0) limit)
    (safe : ∀ key, bit batch key → NoNegativeBelow h limit negative key)
    (candidate : Coded.Candidate h positive negative plan top bound z)
    (bounded : ∀ key, bit batch key → lt key bound) :
    ∃ fresh, Coded.Candidate h positive negative plan top bound fresh ∧
      ∀ key, Coded.Terminal fresh key ↔
        BatchPatch.Terminal (Coded.Terminal z) h positive plan top q batch key := by
  apply BatchPatch.recode candidate (selectedAtRank healthy records) bounded
  intro key added
  obtain ⟨i,a,e,_,_,rank,graph⟩ := (records key).mp added
  exact (safe key added).noWindowSource built inside bottom graph rank

#print axioms selectedCode
#print axioms batchOwnClauses
#print axioms batchSafeBound
#print axioms batchSafeContinuation
#print axioms batchWindowRecode
end LTF.RULES.RankTail.ResponseSaturation
