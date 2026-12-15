import LTF.RULES.RankTailResponsePattern
import LTF.RULES.RankTailBatchPatch
import LTF.RULES.KeyPointBound

/-! Extract the false responding keys at one degree from one
saturated history. Included keys have simultaneous real responses;
an omitted visible target has counter continuations at every later
history in the same family. -/
namespace LTF.RULES.RankTail.RelativeResponses.Pattern
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h nodes anchor initial old q code batch key : M}

def KeyAt (code old q key : M) :=
  ∃ i body env, mark code (atom 4 i body) env ∧
    Degree (atom 4 i body) q ∧ ¬ mark old (atom 4 i body) env ∧
    Key.Graph (num 0) env (atom 4 i body) key

def Batch (code old q batch : M) := ∀ key, bit batch key ↔ KeyAt code old q key

theorem keyDefined (code old q : M) : Definable (KeyAt (M := M) code old q) := by
  unfold Definable KeyAt atom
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

theorem encodeBatch (state : Saturated F h nodes anchor initial)
    (old q bound : M)
    (keys : ∀ c e key, lt (pair c e) nodes →
      Key.Graph (num 0) e c key → lt key bound) :
    ∃ batch, lt batch (pow (num 2) bound) ∧ Batch state.code old q batch := by
  apply Coded.boundedCode (keyDefined state.code old q) bound
  rintro key ⟨i,body,env,hit,_,_,origin⟩
  exact keys _ _ _ ((state.records _).mp hit).1 origin

theorem batchExists (state : Saturated F h nodes anchor initial) (old q : M) :
    ∃ bound batch, lt batch (pow (num 2) bound) ∧ Batch state.code old q batch := by
  obtain ⟨bound,keys⟩ := Key.pointBound nodes
  obtain ⟨batch,small,records⟩ := encodeBatch state old q bound keys
  exact ⟨bound,batch,small,records⟩

/-- All witnesses respond on one common selected history. -/
theorem Batch.responses (state : Saturated F h nodes anchor initial)
    (records : Batch state.code old q batch) (hit : bit batch key) :
    ∃ i body env, lt (pair (atom 4 i body) env) nodes ∧ WF body ∧
      Assignment.Admissible (names h) env ∧ Degree (atom 4 i body) q ∧
      ¬ mark old (atom 4 i body) env ∧
      Key.Graph (num 0) env (atom 4 i body) key ∧
      Responds F h state.cut state.table i body env := by
  obtain ⟨i,body,env,member,rank,denied,origin⟩ := (records key).mp hit
  have source := (state.records _).mp member
  have actual := source.2.unpack
  exact ⟨i,body,env,source.1,actual.1,actual.2.1,rank,denied,origin,actual.2.2⟩

theorem Batch.atRank (state : Saturated F h nodes anchor initial)
    (records : Batch state.code old q batch) : BatchPatch.AtRank q batch := by
  intro key hit
  obtain ⟨i,body,env,_,wf,_,rank,_,origin,_⟩ := Batch.responses state records hit
  exact ⟨Truncate.universalKey origin,atom 4 i body,env,
    RawTree.wfAllIntro i wf,origin,rank⟩

theorem Batch.member (state : Saturated F h nodes anchor initial)
    (records : Batch state.code old q batch) {i body env : M}
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q)
    (denied : ¬ mark old (atom 4 i body) env)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (response : Responds F h state.cut state.table i body env) : bit batch key :=
  (records key).mpr ⟨i,body,env,
    (state.records _).mpr ⟨small,i,body,env,rfl,wf,typed,response⟩,
    rank,denied,origin⟩

theorem Batch.omitted (state : Saturated F h nodes anchor initial)
    (records : Batch state.code old q batch)
    (defined : Definable₂ F) {later fresh i body env : M}
    (above : le state.cut later)
    (history : ExtendibleTables.Prefix state.cut state.table fresh)
    (stable : ExtendibleTables.Extendible F later fresh)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q)
    (denied : ¬ mark old (atom 4 i body) env)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (missing : ¬ bit batch key) :
    ¬ Responds F h later fresh i body env := by
  have absent : ¬ mark state.code (atom 4 i body) env :=
    fun hit => missing ((records key).mpr ⟨i,body,env,hit,rank,denied,origin⟩)
  exact state.omitted defined above history stable small wf typed absent

/-- A missing same-degree false target has a fixed real value and
least update with arbitrarily late counter continuations. Every
counter retains the caller's entire current history in the same F. -/
theorem Batch.counterAt (state : Saturated F h nodes anchor initial)
    (records : Batch state.code old q batch)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    {later fresh i body env : M}
    (above : le state.cut later)
    (history : ExtendibleTables.Prefix state.cut state.table fresh)
    (stable : ExtendibleTables.Extendible F later fresh)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q)
    (denied : ¬ mark old (atom 4 i body) env)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (missing : ¬ bit batch key) :
    ∃ value updated, names h value ∧ Choice.Next env i value updated ∧
      ∀ requested, ∃ cut table, le requested cut ∧ le later cut ∧
        lt (pair body updated) cut ∧ F cut table ∧
        ExtendibleTables.Prefix later fresh table ∧ ¬ mark table body updated ∧
        ExtendibleTables.Extendible F cut table :=
  RelativeResponses.notResponds defined closed
    (Batch.omitted state records defined above history stable
      small wf typed rank denied origin missing)

theorem boundedKey {bound : M}
    (small : lt batch (pow (num 2) bound)) (hit : bit batch key) : lt key bound := by
  apply Classical.byContradiction
  intro outside
  exact BitOrder.noBit
    (lt_of_lt_of_le small (pow_le_pow_two (le_of_not_lt outside))) hit

theorem chooseBatch (defined : Definable₂ F)
    (stable : ExtendibleTables.Extendible F anchor initial)
    (baseline degree : M) :
    ∃ state : Saturated F h nodes anchor initial,
      ∃ bound batch, lt batch (pow (num 2) bound) ∧
        Batch state.code baseline degree batch := by
  obtain ⟨state⟩ := choose defined stable
  obtain ⟨bound,batch,small,records⟩ := batchExists state baseline degree
  exact ⟨state,bound,batch,small,records⟩

#print axioms encodeBatch
#print axioms Batch.responses
#print axioms Batch.atRank
#print axioms Batch.counterAt
#print axioms chooseBatch
end LTF.RULES.RankTail.RelativeResponses.Pattern
