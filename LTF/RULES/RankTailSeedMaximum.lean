import LTF.RULES.RankTailJoint

/-! The greatest degree actually occurring in a fixed signed seed.
The maximization concerns the two original supports, before any later
challenge response is chosen. Empty and atomic seeds have independent
joint completions and do not require a degree at least 16. -/
namespace LTF.RULES.RankTail.SeedRanks
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s r q c e top : M}

def Empty (p s : M) :=
  ∀ c e, ¬(mark p c e ∨ mark s c e)

def Occupied (p s : M) :=
  ∃ c e, mark p c e ∨ mark s c e

def Occurs (p s r : M) :=
  ∃ c e, (mark p c e ∨ mark s c e) ∧ Degree c r

def Upper (p s r : M) :=
  ∀ q, Occurs p s q → le q r

def Maximum (p s r : M) :=
  Occurs p s r ∧ Upper p s r

theorem occursDefined (p s : M) : Definable (Occurs p s) := by
  unfold Definable Occurs
  apply dp_ex
  apply dp_ex
  exact dp_and
    (dp_or (dp_mark (dt_const p) (dt_var 1) (dt_var 0))
      (dp_mark (dt_const s) (dt_var 1) (dt_var 0)))
    (app₂ KeyDegree.defined (dt_var 1) (dt_var 2))

theorem upperDefined (p s : M) : Definable (Upper p s) := by
  unfold Definable Upper le
  apply dp_all
  exact dp_imp (app₁ (occursDefined p s) (dt_var 0))
    (dp_or (dp_lt (dt_var 0) (dt_var 1))
      (dp_eq (dt_var 0) (dt_var 1)))

theorem Occurs.below (seen : Occurs p s r)
    (closed : RankPersistent.Closed top p s) : lt r top := by
  obtain ⟨c,e,hit,degree⟩ := seen
  obtain ⟨_,q,other,small⟩ := closed c e hit
  have equal := KeyDegree.unique degree other
  rw [equal]
  exact small

theorem Maximum.member (largest : Maximum p s r)
    (hit : mark p c e ∨ mark s c e) (degree : Degree c q) : le q r :=
  largest.2 q ⟨c,e,hit,degree⟩

theorem Maximum.below (largest : Maximum p s r)
    (closed : RankPersistent.Closed top p s) : lt r top :=
  largest.1.below closed

theorem Maximum.occupied (largest : Maximum p s r) : Occupied p s := by
  obtain ⟨c,e,hit,_⟩ := largest.1
  exact ⟨c,e,hit⟩

/-- PA's least-number principle is applied to the definable upper-bound
predicate. Leastness makes that bound an actual degree of a seed mark. -/
theorem maximum (closed : RankPersistent.Closed top p s)
    (occupied : Occupied p s) :
    ∃ r, Maximum p s r ∧ lt r top := by
  have initial : Upper p s top :=
    fun _ seen => le_of_lt (seen.below closed)
  obtain ⟨r,upper,least⟩ := Names.least (upperDefined p s) top initial
  have attained : Occurs p s r := by
    apply Classical.byContradiction
    intro absent
    rcases zero_or_succ r with rfl | ⟨previous,rfl⟩
    · obtain ⟨c,e,hit⟩ := occupied
      obtain ⟨q,degree⟩ := KeyDegree.total c
      have seen : Occurs p s q := ⟨c,e,hit,degree⟩
      rcases upper q seen with impossible | equal
      · exact not_lt_zero q impossible
      · exact absent (equal ▸ seen)
    · apply least previous (lt_succ_self previous)
      intro q seen
      rcases upper q seen with smaller | equal
      · exact lt_succ.mp smaller
      · exact (absent (equal ▸ seen)).elim
  exact ⟨r,⟨attained,upper⟩,attained.below closed⟩

theorem emptyOrMaximum (closed : RankPersistent.Closed top p s) :
    Empty p s ∨ ∃ r, Maximum p s r ∧ lt r top := by
  by_cases occupied : Occupied p s
  · exact .inr (maximum closed occupied)
  · exact .inl (fun c e hit => occupied ⟨c,e,hit⟩)

/-- All seed leaves fit below the successor of the attained maximum.
This says nothing about unrelated leaves in a future response mask. -/
theorem Maximum.closed (largest : Maximum p s r)
    (formed : ∀ c e, mark p c e ∨ mark s c e → WF c) :
    RankPersistent.Closed (S r) p s := by
  intro c e hit
  obtain ⟨q,degree⟩ := KeyDegree.total c
  exact ⟨formed c e hit,q,degree,lt_succ.mpr (largest.member hit degree)⟩

theorem Maximum.high (largest : Maximum p s r)
    (source : Live h p s) (notAtomic : ¬AtomicSupport p s) :
    le (num 16) r := by
  apply Classical.byContradiction
  intro low
  apply notAtomic
  intro c e hit
  obtain ⟨i,a,equal | equal | equal⟩ := source.leaf hit
  · exact ⟨i,a,.inl equal⟩
  · exact ⟨i,a,.inr equal⟩
  · obtain ⟨q,degree⟩ := KeyDegree.total c
    exact (low (le_trans (universalDegreeLower (equal ▸ degree))
      (largest.member hit degree))).elim

theorem Empty.atomic (empty : Empty p s) : AtomicSupport p s :=
  fun c e hit => (empty c e hit).elim

theorem Empty.joint (empty : Empty p s) (source : Live h p s) (cut : M) :
    ∃ t, GlobalFiniteTable h p s cut t :=
  source.atomicJoint empty.atomic cut

/-- A concrete three-way consumer. Both easy branches already supply
their joint tables. Only the non-atomic branch supplies a positive
rank bound for the subsequent response-prefix construction. -/
theorem split (source : Live h p s)
    (closed : RankPersistent.Closed top p s) :
    (Empty p s ∧ ∀ cut, ∃ t, GlobalFiniteTable h p s cut t) ∨
    (Occupied p s ∧ AtomicSupport p s ∧
      ∀ cut, ∃ t, GlobalFiniteTable h p s cut t) ∨
    ∃ r, Maximum p s r ∧ lt r top ∧ le (num 16) r := by
  rcases emptyOrMaximum closed with empty | ⟨r,largest,small⟩
  · exact .inl ⟨empty,fun cut => empty.joint source cut⟩
  · by_cases atoms : AtomicSupport p s
    · exact .inr (.inl ⟨largest.occupied,atoms,fun cut => source.atomicJoint atoms cut⟩)
    · exact .inr (.inr ⟨r,largest,small,largest.high source atoms⟩)

#print axioms maximum
#print axioms emptyOrMaximum
#print axioms Maximum.high
#print axioms split
end LTF.RULES.RankTail.SeedRanks
