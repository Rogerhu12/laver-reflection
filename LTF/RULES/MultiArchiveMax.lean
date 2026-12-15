import LTF.RULES.MultiArchiveCandidate
import LTF.RULES.MultiArchivePreference
import LTF.RULES.DistGeneral

/-! One actual archive closes all internally bounded source pairs.
Every query below the pair cutoff uses this same Boolean key reading.
The reverse universal law is local to that finite set of source pairs;
forward universal truth still applies at all actual updates. -/
namespace LTF.RULES.MultiArchiveMax
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open MultiArchive (Candidate Read)
variable {M : Type} [Ops M] [IsPA M]
variable {h e cut archive j a b c : M}

def Maximal (h cut archive : M) :=
  FinitePreference.Ranked (Candidate h cut) MultiArchivePreference.Observes
    cut cut archive

theorem complete (h cut : M) : ∃ archive, Maximal h cut archive :=
  MultiArchivePreference.choose (MultiArchive.candidateDefined h cut)
    ⟨num 0,MultiArchive.empty h cut⟩ cut

theorem Maximal.candidate (best : Maximal h cut archive) :
    Candidate h cut archive := best.1

theorem pointMono {a b : M} (small : le a b) (e : M) :
    le (pair a e) (pair b e) := by
  unfold pair
  exact mul_le_mul_right (pow_le_pow_two small) _

theorem pointSmall {a b : M} (small : le a b) (bound : lt (pair b e) cut) :
    lt (pair a e) cut :=
  lt_of_le_of_lt (pointMono small e) bound

theorem universalIntro (best : Maximal h cut archive)
    (formed : WF b) (small : lt (pair (atom 4 j b) e) cut)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      Read h archive b f) : Read h archive (atom 4 j b) e := by
  apply Classical.byContradiction
  intro denied
  have missing : ¬ mark archive (atom 4 j b) e :=
    fun hit => denied (MultiArchive.archived best.candidate hit)
  obtain ⟨r,degree⟩ := KeyDegree.total (atom 4 j b)
  obtain ⟨out,update,newCandidate⟩ :=
    MultiArchive.insert best.candidate formed small degree body
  exact MultiArchivePreference.noUpdate best newCandidate update
    (RawTree.wfAllIntro j formed) degree small missing

theorem universalIff (best : Maximal h cut archive)
    (formed : WF b) (small : lt (pair (atom 4 j b) e) cut) :
    Read h archive (atom 4 j b) e ↔
      ∀ z, names h z → ∀ f, Assignment.Change e j z f →
        Read h archive b f := by
  constructor
  · intro source z domain f step
    exact MultiArchive.universal best.candidate.2.1 best.candidate.2.2
      formed source domain step
  · exact universalIntro best formed small

theorem counter (best : Maximal h cut archive)
    (formed : WF b) (small : lt (pair (atom 4 j b) e) cut)
    (denied : ¬ Read h archive (atom 4 j b) e) :
    ∃ z, names h z ∧ ∃ f, Assignment.Change e j z f ∧
      ¬ Read h archive b f := by
  apply Classical.byContradiction
  intro none
  apply denied
  apply universalIntro best formed small
  intro z domain f step
  apply Classical.byContradiction
  exact fun bad => none ⟨z,domain,f,step,bad⟩

/-- The two actual raw WF inputs are retained. No standardness
assumption is imposed on the binder, formulas, or query assignment. -/
theorem distribution (best : Maximal h cut archive)
    (wa : WF a) (wb : WF b) (absent : Absent j a)
    (small : lt (pair (DistGeneral.code j a b) e) cut) :
    Read h archive (DistGeneral.code j a b) e := by
  have headLower : lt (atom 4 j b) (DistGeneral.code j a b) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 j b))
      (Choice.rightSmall 3 (atom 4 j (atom 3 a b)) (atom 3 a (atom 4 j b)))
  have headSmall : lt (pair (atom 4 j b) e) cut :=
    pointSmall (.inl headLower) small
  apply (MultiArchive.implication h archive
    (atom 4 j (atom 3 a b)) (atom 3 a (atom 4 j b)) e).mpr
  intro major
  apply (MultiArchive.implication h archive a (atom 4 j b) e).mpr
  intro antecedent
  apply universalIntro best wb headSmall
  intro z domain f step
  have implication := MultiArchive.universal best.candidate.2.1 best.candidate.2.2
    (RawTree.wfImpIntro wa wb) major domain step
  have argument := (MultiArchive.fresh wa absent step).mp antecedent
  exact (MultiArchive.implication h archive a b f).mp implication argument

#print axioms complete
#print axioms universalIntro
#print axioms universalIff
#print axioms counter
#print axioms distribution
end LTF.RULES.MultiArchiveMax
