import LTF.RULES.ArchiveCandidate
import LTF.RULES.ArchivePreference
import LTF.RULES.DistGeneral

/-! One maximal internally finite archive closes every raw
distribution instance in the root prefix, for all internal binders.
The repair theorem returns a member of the same definable family;
neither closure nor universal forwardness is added as an assumption. -/
namespace LTF.RULES.ArchiveMax
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open ArchiveCandidate (Candidate)
variable {M : Type} [Ops M] [IsPA M]
variable {h e cut archive j a b c : M}

def Maximal (h e cut archive : M) :=
  FinitePreference.Ranked (Candidate h e cut) (RankPreference.ByDegree bit)
    cut cut archive

theorem complete (h e cut : M) : ∃ archive, Maximal h e cut archive :=
  ArchivePreference.chooseRaw (ArchiveCandidate.defined h e cut)
    ⟨num 0,ArchiveCandidate.empty h e cut⟩ cut

theorem Maximal.candidate (best : Maximal h e cut archive) :
    Candidate h e cut archive := best.1

/-- Actual truth of every body update forces inclusion at the root
prefix. The arbitrary internal cutoff also bounds the proved source
degree by KeyDegree.nonincrease. -/
theorem universalIntro (best : Maximal h e cut archive)
    (formed : WF b) (small : lt (atom 4 j b) cut)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      KeyArchive.Read h e archive b f) :
    KeyArchive.Read h e archive (atom 4 j b) e := by
  apply Classical.byContradiction
  intro denied
  have missing : ¬ bit archive (atom 4 j b) :=
    fun hit => denied (ArchiveCandidate.archived best.candidate hit)
  obtain ⟨r,degree⟩ := KeyDegree.total (atom 4 j b)
  obtain ⟨out,update,newCandidate⟩ :=
    ArchiveCandidate.insert best.candidate formed small degree body
  exact ArchivePreference.noUpdateRaw best newCandidate update
    (RawTree.wfAllIntro j formed) degree small missing

/-- This converse is local to root formulas below the finite cutoff.
It does not assert a uniform full internal satisfaction predicate at
all query assignments. -/
theorem universalIff (best : Maximal h e cut archive)
    (formed : WF b) (small : lt (atom 4 j b) cut) :
    KeyArchive.Read h e archive (atom 4 j b) e ↔
      ∀ z, names h z → ∀ f, Assignment.Change e j z f →
        KeyArchive.Read h e archive b f := by
  constructor
  · intro source z domain f step
    exact KeyArchive.universal best.candidate.2.1 best.candidate.2.2
      formed source domain step
  · exact universalIntro best formed small

theorem counter (best : Maximal h e cut archive)
    (formed : WF b) (small : lt (atom 4 j b) cut)
    (denied : ¬ KeyArchive.Read h e archive (atom 4 j b) e) :
    ∃ z, names h z ∧ ∃ f, Assignment.Change e j z f ∧
      ¬ KeyArchive.Read h e archive b f := by
  apply Classical.byContradiction
  intro none
  apply denied
  apply universalIntro best formed small
  intro z domain f step
  apply Classical.byContradiction
  exact fun bad => none ⟨z,domain,f,step,bad⟩

/-- Both formation inputs are exactly those supplied by the actual
raw checker. The binder is unrestricted. -/
theorem distribution (best : Maximal h e cut archive)
    (wa : WF a) (wb : WF b) (absent : Absent j a)
    (small : lt (DistGeneral.code j a b) cut) :
    KeyArchive.Read h e archive (DistGeneral.code j a b) e := by
  have innerSmall : lt (atom 3 a (atom 4 j b)) cut :=
    lt_trans (Choice.rightSmall 3 (atom 4 j (atom 3 a b))
      (atom 3 a (atom 4 j b))) small
  have headSmall : lt (atom 4 j b) cut :=
    lt_trans (Choice.rightSmall 3 a (atom 4 j b)) innerSmall
  apply (KeyArchive.implication h e archive
    (atom 4 j (atom 3 a b)) (atom 3 a (atom 4 j b)) e).mpr
  intro major
  apply (KeyArchive.implication h e archive a (atom 4 j b) e).mpr
  intro antecedent
  apply universalIntro best wb headSmall
  intro z domain f step
  have implication := KeyArchive.universal best.candidate.2.1 best.candidate.2.2
    (RawTree.wfImpIntro wa wb) major domain step
  have argument := (KeyArchive.fresh wa absent step).mp antecedent
  exact (KeyArchive.implication h e archive a b f).mp implication argument

#print axioms complete
#print axioms universalIntro
#print axioms universalIff
#print axioms counter
#print axioms distribution
end LTF.RULES.ArchiveMax
