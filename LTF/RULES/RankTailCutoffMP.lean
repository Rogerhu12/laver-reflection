import LTF.RULES.RankTailFirstUniversal
import LTF.RULES.RankTailZeroJoint
import LTF.RULES.RankTailAssignmentCopy
import LTF.RULES.RankTailPositiveForce

/-! A concrete boundary for checked modus ponens at different raw
cutoffs. A genuine persistent singleton asserts Q = forall i U,
where U = forall 0 (0=0). It forces both Q and Q -> U. At U's own
cutoff Q is absent, and an actual checked countertable sets U false.

The conclusion U nevertheless has a genuine new positive support.
Thus this example rejects shrinking the cutoff while keeping the
same support, rather than an existential source-repair statement. -/
namespace LTF.RULES.RankTail.CutoffMP
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e degree p : M}

def inner : M := FirstUniversal.root
def outer (i : M) : M := atom 4 i inner

theorem innerWF : LA2.Checker.WF (inner (M := M)) :=
  FirstUniversal.rootWF

theorem innerDegree : Degree (inner (M := M)) (num 8240) :=
  FirstUniversal.rootDegree

private theorem zeroMark (c e : M) : ¬ mark (num 0 : M) c e :=
  fun hit => not_lt_zero _ (Names.bit_lt hit)

/-- The new inner source is constructed independently at every
actual assignment. No joint-completion hypothesis is used. -/
theorem innerSource (h e : M) :
    ∃ one, RankedLive h (S (num 8240)) one (num 0) ∧
      mark one (inner (M := M)) e ∧
      LocalForces one (num 0) inner e True := by
  have wf : LA2.Checker.WF (atom 0 (num 0 : M) (num 0)) :=
    RawTree.wfEqIntro (num 0) (num 0)
  have good (value : M) (_ : names h value) (updated : M)
      (_ : Next e (num 0) value updated) (challenge : M) :
      ∃ u v, Mask h challenge u v ∧
        RankPersistent.Closed (num 8240) u v ∧
        LocalForces u v (atom 0 (num 0) (num 0)) updated True := by
    refine ⟨num 0,num 0,Mask.empty h challenge,?_,?_⟩
    · intro c f hit
      exact hit.elim (fun yes => (zeroMark c f yes).elim)
        (fun no => (zeroMark c f no).elim)
    · intro row table
      exact iff_of_true
        (table.logical (LA2.Checker.Cases.refl (num 0)) (lt_succ_self _)) trivial
  obtain ⟨one,_,hit,forced,ranked⟩ :=
    genLower wf innerDegree good
  exact ⟨one,ranked,hit,forced⟩

/-- The outer source has a fixed literal singleton seed; its actual
challenge extensions contain the required strictly lower responses. -/
theorem outerSource (h i e : M)
    (rank : Degree (outer i) degree) :
    ∃ one, RankedLive h (S degree) one (num 0) ∧
      (∀ c f, mark one c f ↔ c = outer i ∧ f = e) := by
  have lower : le (S (num 8240 : M)) degree :=
    succ_le_of_lt (KeyDegree.forallBody innerWF rank innerDegree)
  have good (value : M) (_ : names h value) (updated : M)
      (_ : Next e i value updated) (challenge : M) :
      ∃ u v, Mask h challenge u v ∧
        RankPersistent.Closed degree u v ∧
        LocalForces u v inner updated True := by
    obtain ⟨one,source,_,forced⟩ := innerSource h updated
    obtain ⟨u,v,mask,keep,closed⟩ := source challenge
    exact ⟨u,v,mask,fun c f hit => (closed c f hit).mono lower,
      forced.mono keep⟩
  obtain ⟨source,_,hit,_,ranked⟩ := genLower innerWF rank good
  obtain ⟨one,records⟩ := Diagonal.singleton (outer i) e
  have persistent : RankedLive h (S degree) source (num 0) := ranked
  refine ⟨one,persistent.mono ⟨?_,fun c f no => (zeroMark c f no).elim⟩,records⟩
  intro c f present
  obtain ⟨rfl,rfl⟩ := (records c f).mp present
  exact hit

/-- Checked self-instantiation proves the actual large implication. -/
theorem selfImplication (p e i : M) :
    LocalForces p (num 0) (atom 3 (outer i) inner) e True := by
  intro row table
  have whole := lt_succ_self (atom 3 (outer i) (inner (M := M)))
  have head := lt_trans (Choice.leftSmall 3 (outer i) inner) whole
  exact iff_of_true ((table.1.imp whole).mpr
    (table.2.2.2.2.1 i inner innerWF head)) trivial

/-- This is an actual six-field checked table, not a free Boolean
valuation. Its sole positive source lies outside the requested cut. -/
theorem ownCounter
    (records : ∀ c f, mark p c f ↔ c = outer i ∧ f = e)
    (typed : Assignment.Admissible (names h) e) :
    ∃ row, CheckedTables.Family p (num 0) e (S (inner (M := M))) row ∧
      ¬ bit row inner := by
  let cut := S (pair (inner (M := M)) e)
  obtain ⟨table,joint,_,heads⟩ := Coded.zeroJoint
    (Mask.empty h (num 0))
    (fun c f hit => (zeroMark c f hit).elim) cut
  have point : lt (pair (inner (M := M)) e) cut := lt_succ_self _
  obtain ⟨row,actual,matching⟩ := joint.1 inner e typed point
  have denied : ¬ bit row (inner (M := M)) := by
    intro yes
    exact heads (num 0) (atom 0 (num 0) (num 0)) e point
      ((matching inner (lt_succ_self _)).mp yes)
  refine ⟨row,⟨⟨actual.1.1,?_⟩,actual.2⟩,denied⟩
  intro c small
  constructor
  · intro hit
    have equal : c = outer i := ((records c e).mp hit).1
    subst c
    exact (lt_irrefl (inner (M := M))
      (lt_of_lt_of_le (Choice.rightSmall 4 i inner) (lt_succ.mp small))).elim
  · exact fun hit => (zeroMark c e hit).elim

/-- Genuine persistent premises do not validate same-support MP
when its conclusion is read at the smaller raw cutoff. A new
genuine support for that conclusion is included in the result. -/
theorem witnessed (h i e : M)
    (typed : Assignment.Admissible (names h) e) :
    ∃ degree p fresh,
      Degree (outer i) degree ∧
      RankedLive h (S degree) p (num 0) ∧
      LocalForces p (num 0) (outer i) e True ∧
      LocalForces p (num 0) (atom 3 (outer i) inner) e True ∧
      ¬ LocalForces p (num 0) inner e True ∧
      RankedLive h (S (num 8240)) fresh (num 0) ∧
      mark fresh inner e ∧ LocalForces fresh (num 0) inner e True := by
  obtain ⟨degree,rank⟩ := KeyDegree.total (outer i)
  obtain ⟨p,source,records⟩ := outerSource h i e rank
  obtain ⟨row,actual,denied⟩ := ownCounter records typed
  obtain ⟨fresh,repaired,hit,forced⟩ := innerSource h e
  exact ⟨degree,p,fresh,rank,source,
    LocalForces.byPositive ((records _ _).mpr ⟨rfl,rfl⟩),
    selfImplication p e i,
    fun impossible => denied ((impossible row actual).mpr trivial),
    repaired,hit,forced⟩

#print axioms innerSource
#print axioms outerSource
#print axioms ownCounter
#print axioms witnessed
end LTF.RULES.RankTail.CutoffMP
