import LTF.RULES.MultiArchiveMax
import LTF.RULES.MultiArchiveRulesRead
import LTF.RULES.RawCatalogue

/-! All raw logical cases and the actual ticket-certified compiled
catalogue are read in one finite source-pair archive. Only the reverse
universal operation uses the finite pair bound. -/
namespace LTF.RULES.MultiArchiveLogical
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open Diagonal (atom)
open Tower (names)
open MultiArchive (Read)
open MultiArchiveMax (Maximal)
variable {M : Type} [Ops M] [IsPA M]
variable {h archive cut e o c : M}

theorem logical (best : Maximal h cut archive)
    (admitted : Assignment.Admissible (names h) e)
    (checked : LA2.Checker.Cases o c) (small : lt (pair c e) cut) :
    Read h archive c e := by
  cases checked with
  | k a b _ _ => exact MultiArchive.K h archive a b e
  | s a b c _ _ _ => exact MultiArchive.Srule h archive a b c e
  | contra a b _ _ => exact MultiArchive.contra h archive b a e
  | inst x y a d wf safe sub =>
    exact MultiArchive.instantiation best.candidate.2.1 best.candidate.2.2
      admitted wf safe sub
  | dist x a b wa wb absent =>
    exact MultiArchiveMax.distribution best wa wb absent small
  | refl x => exact MultiArchive.reflexive best.candidate.2.1 admitted x
  | repl x y a d wf safe sub =>
    exact MultiArchive.substitution best.candidate.2.1 admitted wf safe sub

theorem built (best : Maximal h cut archive)
    (admitted : Assignment.Admissible (names h) e)
    (checked : RawCatalogue.Built o c) (small : lt (pair c e) cut) :
    Read h archive c e := by
  cases checked with
  | k a b => exact MultiArchive.K h archive a b e
  | s a b c => exact MultiArchive.Srule h archive a b c e
  | contra a b => exact MultiArchive.contra h archive b a e
  | selfInst x a wf =>
    apply (MultiArchive.implication h archive (atom 4 x a) a e).mpr
    exact MultiArchive.self best.candidate.2.1 best.candidate.2.2 admitted wf
  | dist x a b wa wb absent =>
    exact MultiArchiveMax.distribution best wa wb absent small

theorem accepted (best : Maximal h cut archive)
    (admitted : Assignment.Admissible (names h) e)
    (ρ : Fin 8 → M) (passed : sat ρ (B.prfAt (.var 1) (.var 0)))
    {x suffix tag args : M} (logicalTag : lt tag (num 7))
    (shape : ρ 1 = row x (one 0 (pair tag args)) suffix)
    (small : lt (pair (ρ 0) e) cut) :
    ρ 0 = x ∧ Read h archive (ρ 0) e := by
  obtain ⟨same,source⟩ := RawCatalogue.source ρ passed x suffix tag args logicalTag shape
  refine ⟨same,?_⟩
  rcases source with raw | compiled
  · exact logical best admitted (LA2.Checker.splitLogical raw) small
  · exact built best admitted compiled small

/-- The archive is chosen before any query assignment, origin, or
accepted row is inspected. All bounded source pairs share it. -/
theorem joint (h cut : M) :
    ∃ archive, Maximal h cut archive ∧
      ∀ e o c, Assignment.Admissible (names h) e →
        (LA2.Checker.Cases o c ∨ RawCatalogue.Built o c) →
        lt (pair c e) cut → Read h archive c e := by
  obtain ⟨archive,best⟩ := MultiArchiveMax.complete h cut
  exact ⟨archive,best,fun e o c admitted checked small =>
    checked.elim (fun raw => logical best admitted raw small)
      (fun compiled => built best admitted compiled small)⟩

#print axioms logical
#print axioms built
#print axioms accepted
#print axioms joint
end LTF.RULES.MultiArchiveLogical
