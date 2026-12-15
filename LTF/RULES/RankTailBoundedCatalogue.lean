import LTF.RULES.RankTailBoundedBudget
import LTF.RULES.RankTailBoundedClauses

/-! The finite response minimum is consumed by the actual catalogue.
One continuation satisfies every selected-head row and every actual
goal in its split. The value interval remains the one fixed by the
catalogue budget, while the requested continuation cutoff may grow. -/
namespace LTF.RULES.RankTail.BoundedResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS values nodes anchor initial sourceCut rows
  aliasNodes points : M}

def OwnRows (h rows key table : M) :=
  ∀ head tail env, FiniteCut.At rows head tail env →
    Assignment.Admissible (names h) env →
    Key.Graph (num 0) env head key → mark table tail env

/-- The catalogue's actual At rows provide the alias-point bounds;
the minimum supplies all three raw clauses at the same table. -/
theorem Minimum.catalogueRows
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h values nodes anchor initial)
    (room : le nodes anchor)
    (budget : Budget sourceCut rows aliasNodes points)
    (valuesRoom : le (prefixWitnessLimit aliasNodes) values)
    (valid : FiniteCut.Valid rows)
    {cut table : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table)
    (stable : ExtendibleTables.Extendible F cut table)
    (pointsRoom : le points cut) :
    OwnRows h rows selected.key table := by
  intro head tail env row typed graph
  exact Minimum.clause actual selected room above history stable
    (valid head tail env row) typed (budget.headPoint row) valuesRoom
    (lt_of_lt_of_le (budget.tailPoint row) pointsRoom) graph

theorem OwnRows.goals {key table kept goals : M}
    (own : OwnRows h rows key table)
    (split : FiniteCut.Split key rows kept goals) :
    ∀ tail env, Assignment.Admissible (names h) env →
      mark goals tail env → mark table tail env := by
  intro tail env typed marked
  obtain ⟨head,row,graph⟩ := (split.2 tail env).mp marked
  exact own head tail env row typed graph

/-- The finite catalogue is fixed before the requested later cutoff.
No new value range is needed just to continue farther in this same
family, and every prior family condition stays on the chosen table. -/
theorem Minimum.catalogueAnswer
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h values nodes anchor initial)
    (room : le nodes anchor)
    (budget : Budget sourceCut rows aliasNodes points)
    (valuesRoom : le (prefixWitnessLimit aliasNodes) values)
    (valid : FiniteCut.Valid rows) (requested : M) :
    ∃ cut table, le requested cut ∧ le points cut ∧
      le selected.historyCut cut ∧ F cut table ∧
      ExtendibleTables.Prefix selected.historyCut selected.history table ∧
      ExtendibleTables.Extendible F cut table ∧
      OwnRows h rows selected.key table := by
  let cut := add selected.historyCut (add requested points)
  obtain ⟨table,good,history,stable⟩ :=
    selected.stable.extend defined closed cut
  have above : le selected.historyCut cut :=
    le_add_right selected.historyCut (add requested points)
  have rest : le (add requested points) cut :=
    le_add_left selected.historyCut (add requested points)
  have requestedRoom : le requested cut :=
    le_trans (le_add_right requested points) rest
  have pointsRoom : le points cut := le_trans (le_add_left requested points) rest
  exact ⟨cut,table,requestedRoom,pointsRoom,above,good,history,stable,
    Minimum.catalogueRows actual selected room budget valuesRoom valid
      above history stable pointsRoom⟩

/-- This is cofinality for one actual finite catalogue, not an
unbounded OwnReady assertion over newly introduced rows. -/
theorem Minimum.catalogueCofinal
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h values nodes anchor initial)
    (room : le nodes anchor)
    (budget : Budget sourceCut rows aliasNodes points)
    (valuesRoom : le (prefixWitnessLimit aliasNodes) values)
    (valid : FiniteCut.Valid rows) (requested : M) :
    ∃ table, F requested table ∧ OwnRows h rows selected.key table := by
  obtain ⟨cut,table,large,_,_,good,_,_,own⟩ :=
    Minimum.catalogueAnswer defined closed actual selected room budget valuesRoom valid requested
  exact ⟨table,closed large good,own⟩

/-- The key cutoff is chosen from the fixed catalogue/query budget
before the later family member. Every later request returns one actual
coded reading, all original rows checked, and every selected tail true. -/
theorem Minimum.encodedCatalogue
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h values nodes anchor initial)
    (room : le nodes anchor)
    (budget : Budget sourceCut rows aliasNodes points)
    (valuesRoom : le (prefixWitnessLimit aliasNodes) values)
    (valid : FiniteCut.Valid rows)
    {goalCut originalCut queryCut : M}
    (queries : FiniteRefutation.Queries rows goalCut originalCut queryCut) :
    ∃ keyBound, ∀ requested, ∃ cut table code,
      le requested cut ∧ le (add points queryCut) cut ∧
      le selected.historyCut cut ∧ F cut table ∧
      ExtendibleTables.Prefix selected.historyCut selected.history table ∧
      ExtendibleTables.Extendible F cut table ∧
      lt code (pow (num 2) keyBound) ∧
      FiniteRefutation.Checked h rows code ∧
      (∀ c e, WF c → Assignment.Admissible (names h) e →
        lt (pair c e) (add points queryCut) →
          (Truncate.Read (Coded.Terminal code) c e ↔ mark table c e)) ∧
      ∀ head tail env, FiniteCut.At rows head tail env →
        Assignment.Admissible (names h) env →
        Key.Graph (num 0) env head selected.key →
          Truncate.Read (Coded.Terminal code) tail env := by
  let window := add points queryCut
  obtain ⟨keyBound,keys⟩ := Key.pointBound window
  refine ⟨keyBound,?_⟩
  intro requested
  obtain ⟨cut,table,large,_,above,good,history,stable,own⟩ :=
    Minimum.catalogueAnswer defined closed actual selected room budget valuesRoom valid
      (add requested window)
  have requestedRoom : le requested cut :=
    le_trans (le_add_right requested window) large
  have windowRoom : le window cut := le_trans (le_add_left requested window) large
  have response := actual cut table good
  obtain ⟨p,s,u,v,source,keep,left,right,joint⟩ := response.1
  obtain ⟨code,bounded,_,matching⟩ := Coded.encodeAtBound keys
    (joint.restrict windowRoom) (response.2.restrict windowRoom).tableAtoms
  have queryRoom : le queryCut cut :=
    le_trans (le_add_left points queryCut) windowRoom
  have checked : FiniteRefutation.Checked h rows code :=
    FiniteRefutation.Queries.checked queries valid (joint.restrict queryRoom)
      (fun c e wf typed small => matching c e wf typed
        (lt_of_lt_of_le small (le_add_left points queryCut)))
  refine ⟨cut,table,code,requestedRoom,windowRoom,above,good,history,stable,
    bounded,checked,matching,?_⟩
  intro head tail env row typed graph
  have formed : WF tail := by
    obtain ⟨degree,rank⟩ := KeyDegree.total head
    exact RankBoolean.formed ((valid head tail env row).lower rank)
  exact (matching tail env formed typed
    (lt_of_lt_of_le (budget.tailPoint row) (le_add_right points queryCut))).mpr
    (own head tail env row typed graph)

#print axioms Minimum.catalogueRows
#print axioms OwnRows.goals
#print axioms Minimum.catalogueAnswer
#print axioms Minimum.catalogueCofinal
#print axioms Minimum.encodedCatalogue
end LTF.RULES.RankTail.BoundedResponses
