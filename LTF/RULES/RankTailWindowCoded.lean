import LTF.RULES.RankTailNegativeWindows
import LTF.RULES.RankTailTruncatedJoint

/-! Recover negative window-source signs from an actual coded
reading. A finite checked table is constructed from the three raw
lower-major rule families; no joint-completion premise is supplied.
The original universal bit code is preserved. -/
namespace LTF.RULES.RankTail.WindowSigns
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s seed n start plan top bottom cut boundary keyBound code rows : M}

/-- The finite table is produced from the supplied actual raw rows
and the coded reading's genuine atomic interpretation. It preserves
every queried Boolean hull strictly below the boundary. -/
theorem codedTable
    (laws : Truncate.LowAt (Coded.Terminal code) h boundary cut) :
    ∃ t, GlobalFiniteTable h (num 0) (num 0) cut t ∧
      Coded.TableAtoms h cut t ∧
      ∀ c e, lt (pair c e) cut → RankBoolean.Hull boundary c →
        (mark t c e ↔ Truncate.Read (Coded.Terminal code) c e) := by
  have empty (c e : M) : ¬ mark (num 0) c e :=
    fun hit => not_lt_zero _ (Names.bit_lt hit)
  have closed : RankPersistent.Closed boundary (num 0) (num 0) := by
    intro c e hit
    exact (hit.elim (empty c e) (empty c e)).elim
  have signs : ∀ c e, Assignment.Admissible (names h) e →
      lt (pair c e) cut →
      (mark (num 0) c e → Truncate.Read (Coded.Terminal code) c e) ∧
      (mark (num 0) c e → ¬ Truncate.Read (Coded.Terminal code) c e) :=
    fun c e _ _ => ⟨fun hit => (empty c e hit).elim,
      fun hit => (empty c e hit).elim⟩
  obtain ⟨t,logical,matching,preserved⟩ :=
    Truncate.jointFromLow (Coded.terminalDefined code) (Coded.atomicAt code)
      laws closed signs
  have atoms : Coded.TableAtoms h cut t := by
    intro i j e x y admitted left right
    constructor
    · intro small
      exact (matching (atom 0 i j) e small).trans
        ((Truncate.codedAtomic code boundary ⟨i,j,.inl rfl⟩).trans
          (Coded.equality (num 0) left right))
    · intro small
      exact (matching (atom 1 i j) e small).trans
        ((Truncate.codedAtomic code boundary ⟨i,j,.inr rfl⟩).trans
          (Coded.membership (num 0) left right))
  exact ⟨t,logical,atoms,preserved⟩

/-- All negative source keys are ruled out in this very same
universal bit code. Only positive source-key signs are assumed. -/
theorem codedNegative
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (room : le (pair bottom bottom) cut) (inside : le top boundary)
    (source : Mask h b p s)
    (laws : Truncate.LowAt (Coded.Terminal code) h boundary cut)
    (positive : ∀ key, Windows.Source h p plan top key → Coded.Terminal code key) :
    ∀ key, Windows.Source h s plan top key → ¬ Coded.Terminal code key := by
  obtain ⟨t,logical,atoms,matching⟩ := codedTable laws
  have yes : Positive h p plan top t := by
    intro c e degree window marked typed rank below read small
    have wf := source.formed (.inl marked)
    have member : RankSlice.Family boundary c :=
      ⟨wf,degree,rank,lt_of_lt_of_le below inside⟩
    obtain ⟨key,graph⟩ := Key.total e c (num 0)
    have seen := Windows.sourceAt marked wf typed rank below read small graph
    have original : Truncate.Read (Coded.Terminal code) c e :=
      (Coded.readLeaf (source.leaf (.inl marked)) graph).mpr (positive key seen)
    exact (matching c e
      (pointInTable built within first room below read small)
      (RankBoolean.base member)).mpr original
  have no := negatives built within first room source logical atoms yes
  intro key seen terminalTrue
  obtain ⟨c,e,degree,window,marked,wf,typed,rank,below,read,small,graph⟩ := seen
  have member : RankSlice.Family boundary c :=
    ⟨wf,degree,rank,lt_of_lt_of_le below inside⟩
  have original : Truncate.Read (Coded.Terminal code) c e :=
    (Coded.readLeaf (source.leaf (.inr marked)) graph).mpr terminalTrue
  exact no c e degree window marked typed rank below read small
    ((matching c e (pointInTable built within first room below read small)
      (RankBoolean.base member)).mpr original)

/-- No recoding is necessary: the original bounded code now meets
all three fields of the actual Coded.Candidate definition. -/
theorem candidateFromPositive
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (room : le (pair bottom bottom) cut) (inside : le top boundary)
    (source : Mask h b p s)
    (laws : Truncate.LowAt (Coded.Terminal code) h boundary cut)
    (bounded : lt code (pow (num 2) keyBound))
    (positive : ∀ key, Windows.Source h p plan top key → Coded.Terminal code key) :
    Coded.Candidate h p s plan top keyBound code :=
  ⟨bounded,positive,codedNegative built within first room inside source laws positive⟩

/-- A supplied finite catalogue is consumed through its actual raw
clauses, including the original Safe/Subst and freshness checks. -/
theorem candidateOfCatalogue
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (room : le (pair bottom bottom) cut) (inside : le top boundary)
    (source : Mask h b p s)
    (catalog : FiniteCut.Catalogue cut rows)
    (satisfied : FiniteCut.Satisfied (Coded.Terminal code) rows)
    (bounded : lt code (pow (num 2) keyBound))
    (positive : ∀ key, Windows.Source h p plan top key → Coded.Terminal code key) :
    Coded.Candidate h p s plan top keyBound code := by
  have laws : Truncate.LowAt (Coded.Terminal code) h boundary cut := by
    intro c e admitted point
    exact catalog.lowLaws (Coded.terminalDefined code) satisfied
      (succ_le_of_lt (lt_trans (fst_lt_pair c e) point))
      (lt_trans (snd_lt_pair c e) point) (r := boundary)
  exact candidateFromPositive built within first room inside source laws bounded positive

/-- The plan, ambient query prefix and internally coded raw
catalogue are all chosen before any response Mask or valuation. -/
theorem catalogueSetup (seed n start : M) :
    ∃ plan bottom rows, Windows.Plan (Windows.Cover seed) n start plan ∧
      Lookup plan (num 0) bottom ∧
      FiniteCut.Catalogue (pair bottom bottom) rows ∧
      ∀ h b p s top boundary keyBound code : M,
        le top n → le top boundary → Mask h b p s →
        FiniteCut.Satisfied (Coded.Terminal code) rows →
        lt code (pow (num 2) keyBound) →
        (∀ key, Windows.Source h p plan top key → Coded.Terminal code key) →
        Coded.Candidate h p s plan top keyBound code := by
  obtain ⟨plan,built⟩ := Windows.build seed n start
  obtain ⟨bottom,first⟩ := Diagonal.existsLookup plan (num 0)
  obtain ⟨rows,catalog⟩ := FiniteCut.catalogue (pair bottom bottom)
  exact ⟨plan,bottom,rows,built,first,catalog,
    fun _ _ _ _ _ _ _ _ within inside source satisfied bounded positive =>
      candidateOfCatalogue built within first (.inr rfl) inside
        source catalog satisfied bounded positive⟩

#print axioms codedTable
#print axioms codedNegative
#print axioms candidateFromPositive
#print axioms candidateOfCatalogue
#print axioms catalogueSetup
end LTF.RULES.RankTail.WindowSigns
