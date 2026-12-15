import LTF.RULES.ArchiveMax
import LTF.RULES.ArchiveRulesRead
import LTF.RULES.CheckedRules

/-! All checked logical families are read by one actual original-Free
compatible table. The finite archive is constructed, and every original
live mark is retained. No conclusion here changes the H6 reading or
asserts the original Origin obligations. -/
namespace LTF.RULES.ArchiveTable
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open ArchiveMax (Maximal)
variable {M : Type} [Ops M] [IsPA M]
variable {h e archive cut p s t : M}

def Reads (h e archive cut t : M) :=
  ∀ c, lt c cut → WF c → (bit t c ↔ KeyArchive.Read h e archive c e)

def CheckedSelfLaw (cut t : M) :=
  ∀ x a, WF a → lt (atom 4 x a) cut → bit t (atom 4 x a) → bit t a

theorem complete (best : Maximal h e cut archive)
    (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) :
    ∃ t, Free.Compatible p s cut e t ∧ Reads h e archive cut t := by
  obtain ⟨t,table,reading⟩ :=
    KeyArchive.completeSource best.candidate.2.1 old admitted cut
  refine ⟨t,table,?_⟩
  intro c small wf
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  exact (reading c key small wf graph).trans (KeyArchive.readAt graph).symm

theorem instantiation (best : Maximal h e cut archive)
    (admitted : Assignment.Admissible (names h) e)
    (reading : Reads h e archive cut t) : KeyTruth.InstLaw cut t := by
  intro x y a d small wf safe run
  have formed := RawTree.wfImpIntro (RawTree.wfAllIntro x wf) (RawTree.substWF wf run)
  exact (reading _ small formed).mpr
    (KeyArchive.instantiation best.candidate.2.1 best.candidate.2.2 admitted wf safe run)

theorem distribution (best : Maximal h e cut archive)
    (reading : Reads h e archive cut t) : CheckedRules.CheckedDistLaw cut t := by
  intro j a b wa wb absent small
  have formed := RawTree.wfImpIntro (RawTree.wfAllIntro j (RawTree.wfImpIntro wa wb))
    (RawTree.wfImpIntro wa (RawTree.wfAllIntro j wb))
  exact (reading _ small formed).mpr (ArchiveMax.distribution best wa wb absent small)

theorem substitution (best : Maximal h e cut archive)
    (admitted : Assignment.Admissible (names h) e)
    (reading : Reads h e archive cut t) : EqualityCompletion.Law cut t := by
  intro x y a d small wf safe run
  have formed := RawTree.wfImpIntro (RawTree.wfEqIntro x y)
    (RawTree.wfImpIntro wf (RawTree.substWF wf run))
  exact (reading _ small formed).mpr
    (KeyArchive.substitution best.candidate.2.1 admitted wf safe run)

theorem self (best : Maximal h e cut archive)
    (admitted : Assignment.Admissible (names h) e)
    (reading : Reads h e archive cut t) : CheckedSelfLaw cut t := by
  intro x a wf small yes
  have source := (reading _ small (RawTree.wfAllIntro x wf)).mp yes
  exact (reading a (lt_trans (Choice.rightSmall 4 x a) small) wf).mpr
    (KeyArchive.self best.candidate.2.1 best.candidate.2.2 admitted wf source)

theorem reflexive (best : Maximal h e cut archive)
    (admitted : Assignment.Admissible (names h) e)
    (reading : Reads h e archive cut t) :
    ∀ x, lt (atom 0 x x) cut → bit t (atom 0 x x) := by
  intro x small
  exact (reading _ small (RawTree.wfEqIntro x x)).mpr
    (KeyArchive.reflexive best.candidate.2.1 admitted x)

/-- This is one table for all binders and all actual raw checker
cases. The original support need not be confined to well-formed codes. -/
theorem joint (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ archive t, Maximal h e cut archive ∧
      Free.Compatible p s cut e t ∧ Reads h e archive cut t ∧
      KeyTruth.InstLaw cut t ∧ CheckedRules.CheckedDistLaw cut t ∧
      EqualityCompletion.Law cut t ∧ CheckedSelfLaw cut t ∧
      ∀ o c, LA2.Checker.Cases o c → lt c cut → bit t c := by
  obtain ⟨archive,best⟩ := ArchiveMax.complete h e cut
  obtain ⟨t,table,reading⟩ := complete best old admitted
  have inst := instantiation best admitted reading
  have dist := distribution best reading
  have equality := substitution best admitted reading
  have own := self best admitted reading
  have refl := reflexive best admitted reading
  exact ⟨archive,t,best,table,reading,inst,dist,equality,own,
    fun _ _ checked small => CheckedRules.logical table.1 inst dist equality refl checked small⟩

/-- The final public existence statement has only the original live
support and admissibility inputs, with no candidate or semantic
coherence parameter. -/
theorem checked (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, Free.Compatible p s cut e t ∧
      KeyTruth.InstLaw cut t ∧ CheckedRules.CheckedDistLaw cut t ∧
      EqualityCompletion.Law cut t ∧ CheckedSelfLaw cut t ∧
      ∀ o c, LA2.Checker.Cases o c → lt c cut → bit t c := by
  obtain ⟨_,t,_,table,_,inst,dist,equality,own,logical⟩ := joint old admitted cut
  exact ⟨t,table,inst,dist,equality,own,logical⟩

#print axioms complete
#print axioms instantiation
#print axioms distribution
#print axioms self
#print axioms joint
#print axioms checked
end LTF.RULES.ArchiveTable
