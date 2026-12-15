import LTF.RULES.RankTailSeedExit

/-! All three actual raw tails of a fixed positive seed.
Instantiation and self use the literal positive body response in
the same lower table. Distribution uses the finite child exit.
Only old catalogue observations are matched to the coded reading;
actual update queries never require such matching. -/
namespace LTF.RULES.RankTail.SeedClauses
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s plan top bound z planSeed n start bottom rows nodes points
  challenge u v table original goals : M}

/-- The actual direct counter already lives in the table. Its
endpoint contradicts the original positive parent response there.
The parent's bit in the proposed reading is not an input. -/
theorem directFromSource {i body originEnv head tail env key degree : M}
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p top u) (right : RankSlice.Slice s top v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : FiniteTableTests.Agrees P h nodes table)
    (marked : mark p (atom 4 i body) originEnv)
    (rank : Degree (atom 4 i body) degree) (rankRoom : le degree top)
    (typedSource : Assignment.Admissible (names h) originEnv)
    (sourcePoint : lt (pair (atom 4 i body) originEnv) bottom)
    (row : FiniteCut.At rows head tail env)
    (law : FiniteResponses.Direct head tail)
    (typed : Assignment.Admissible (names h) env)
    (root : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (aliasHead : Key.Graph (num 0) env head key) :
    Read P tail env := by
  apply Classical.byContradiction
  intro denied
  have formed : WF body := NormImages.wfAll (source.formed (.inl marked))
  have failed : FiniteTests.Direct P h rows i originEnv body :=
    ⟨formed,head,tail,env,key,row,law,typed,root,aliasHead,denied⟩
  obtain ⟨value,updated,below,domain,next,no⟩ :=
    FiniteTableTests.directCounter budget joint matching typedSource
      (budget.sourcePoint sourcePoint) failed
  have query := budget.allUpdates i body originEnv value updated
    (budget.sourcePoint sourcePoint) below next
  obtain ⟨actual,actualNext,forced⟩ :=
    ((source (atom 4 i body) originEnv (.inl marked)).2.2.2
      i body degree rfl rank).1 marked value
        (.inl (lt_of_lt_of_le below large)) domain
  have same : actual = updated := Choice.nextUnique actualNext next
  subst actual
  exact no ((joint.forces (Assignment.preserves typedSource domain next.1) query
    (FiniteMarked.TailForces.onHigher forced rankRoom left right)).mpr trivial)

/-- Every actual catalogue row whose head is a value-key alias of
an original positive universal. E may be the coded reading or the
literal bit relation of the same actual table. -/
def Tails (E : M → M → Prop) (h original rows : M) :=
  ∀ i body originEnv head tail env key,
    mark original (atom 4 i body) originEnv →
    WF body → Assignment.Admissible (names h) originEnv →
    FiniteCut.At rows head tail env →
    Assignment.Admissible (names h) env →
    Key.Graph (num 0) originEnv (atom 4 i body) key →
    Key.Graph (num 0) env head key → E tail env

/-- Instantiation, distribution and self for the entire fixed
original support, simultaneously in one proposed reading and one
actual table. All raw Safe/Subst/freshness checks come from the
actual catalogue's Clause proof. -/
theorem allFromBest
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover planSeed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p top u) (right : RankSlice.Slice s top v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : FiniteTableTests.Agrees (Coded.Terminal z) h nodes table)
    (kept : ∀ c e, mark original c e → mark p c e)
    (originalRoom : le original bottom)
    (ranks : ∀ c e, mark original c e →
      ∃ degree, Degree c degree ∧ le degree top) :
    Tails (Read (Coded.Terminal z)) h original rows := by
  have distributions := SeedDistributions.allRowsFromBest best built within first
    keys catalog budget source large left right joint matching kept originalRoom ranks
  intro i body originEnv head tail env key marked formed typedSource
    row typed root aliasHead
  obtain ⟨degree,rank,rankRoom⟩ := ranks _ _ marked
  have sourcePoint : lt (pair (atom 4 i body) originEnv) bottom :=
    lt_of_lt_of_le (Names.bit_lt marked) originalRoom
  rcases catalog.valid head tail env row with instantiation | distribution | own
  · exact directFromSource budget source large left right joint matching
      (kept _ _ marked) rank rankRoom typedSource sourcePoint row
      (.inl instantiation) typed root aliasHead
  · obtain ⟨j,a,b,headEqual,tailEqual,wa,wb,fresh⟩ := distribution
    subst head tail
    have binders := Patch.sameBinder root aliasHead
    subst j
    exact distributions i body originEnv a b env key marked formed typedSource
      row wa wb fresh typed root aliasHead
  · exact directFromSource budget source large left right joint matching
      (kept _ _ marked) rank rankRoom typedSource sourcePoint row
      (.inr own) typed root aliasHead

/-- Reading all owned tails in the very same table uses the
catalogue's existing tail bounds; no new update matching is needed. -/
theorem Tails.intoTable
    (every : Tails (Read P) h original rows)
    (valid : FiniteCut.Valid rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (matching : FiniteTableTests.Agrees P h nodes table) :
    Tails (mark table) h original rows := by
  intro i body originEnv head tail env key marked formed sourceTyped
    row typed root aliasHead
  obtain ⟨degree,rank⟩ := KeyDegree.total head
  have tailWF : WF tail := RankBoolean.formed ((valid head tail env row).lower rank)
  exact (matching tail env tailWF typed ((budget.2.2.1 _ _ _ row).2)).mp
    (every i body originEnv head tail env key marked formed sourceTyped
      row typed root aliasHead)

theorem Tails.distributions
    (every : Tails (Read P) h original rows) :
    SeedDistributions.AllRows P h original rows := by
  intro i body originEnv a b env key marked formed sourceTyped
    row wa wb fresh typed root aliasHead
  exact every i body originEnv (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b))
    env key marked formed sourceTyped row typed root aliasHead

theorem Tails.canonicalGoals
    (every : Tails (Read P) h original rows)
    (records : SeedDistributions.Goals h original rows goals) :
    FiniteCut.Demands P goals :=
  records.readingIff.mpr every.distributions

/-- Ownership refers to a real original marker and its actual
admitted assignment, together with the literal value-key alias. -/
def Owner (h original head env : M) :=
  ∃ i body originEnv key,
    mark original (atom 4 i body) originEnv ∧ WF body ∧
    Assignment.Admissible (names h) originEnv ∧
    Assignment.Admissible (names h) env ∧
    Key.Graph (num 0) originEnv (atom 4 i body) key ∧
    Key.Graph (num 0) env head key

theorem ownerDefined (h original : M) :
    Definable₂ (Owner h original (M := M)) := by
  unfold Definable₂ Owner atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_ex

def OwnedRows (h original rows selected : M) :=
  ∀ head tail env, FiniteCut.At selected head tail env ↔
    FiniteCut.At rows head tail env ∧ Owner h original head env

/-- This is an actual finite subcatalogue, selected solely from the
fixed original support and raw catalogue. It does not inspect the
later response Mask, Best, or any table truth value. -/
theorem collectOwned (h original rows : M) :
    ∃ selected, lt selected (pow (num 2) rows) ∧
      OwnedRows h original rows selected := by
  let R := fun point : M => ∃ head tail env,
    point = pair head (pair tail env) ∧
    FiniteCut.At rows head tail env ∧ Owner h original head env
  have defined : Definable R := by
    unfold Definable R FiniteCut.At
    repeat' first
      | apply app₂ (ownerDefined h original)
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_and
      | apply dp_ex
  obtain ⟨selected,small,records⟩ := Coded.boundedCode defined rows (by
    rintro point ⟨head,tail,env,rfl,hit,_⟩
    exact Names.bit_lt hit)
  refine ⟨selected,small,?_⟩
  intro head tail env
  constructor
  · intro hit
    obtain ⟨otherHead,otherTail,otherEnv,equal,row,owner⟩ :=
      (records (pair head (pair tail env))).mp hit
    have heads := (pair_inj equal).1
    have remaining := pair_inj (pair_inj equal).2
    simpa only [heads,remaining.1,remaining.2] using (And.intro row owner)
  · rintro ⟨row,owner⟩
    exact (records (pair head (pair tail env))).mpr ⟨head,tail,env,rfl,row,owner⟩

theorem OwnedRows.valid {selected : M}
    (selection : OwnedRows h original rows selected)
    (valid : FiniteCut.Valid rows) : FiniteCut.Valid selected :=
  fun head tail env hit => valid head tail env ((selection head tail env).mp hit).1

/-- Every selected row has a true tail, so its literal raw
implication is satisfied even if its parent head was already true.
This is the concrete Satisfied interface used by the table assembly. -/
theorem Tails.owned {selected : M}
    (every : Tails (Read P) h original rows)
    (selection : OwnedRows h original rows selected) :
    FiniteCut.Satisfied P selected := by
  intro head tail env hit _
  obtain ⟨row,i,body,originEnv,key,marked,formed,sourceTyped,typed,root,aliasHead⟩ :=
    (selection head tail env).mp hit
  exact every i body originEnv head tail env key marked formed sourceTyped
    row typed root aliasHead

/-- A real finite code of satisfied original-source rows, including
all three Clause alternatives, with the original raw validity proof. -/
theorem Tails.complete {P : M → Prop}
    (every : Tails (Read P) h original rows)
    (valid : FiniteCut.Valid rows) :
    ∃ selected, lt selected (pow (num 2) rows) ∧
      OwnedRows h original rows selected ∧
      FiniteCut.Valid selected ∧ FiniteCut.Satisfied P selected := by
  obtain ⟨selected,small,selection⟩ := collectOwned h original rows
  exact ⟨selected,small,selection,selection.valid valid,every.owned selection⟩

#print axioms directFromSource
#print axioms allFromBest
#print axioms Tails.intoTable
#print axioms Tails.canonicalGoals
#print axioms collectOwned
#print axioms Tails.complete
end LTF.RULES.RankTail.SeedClauses
