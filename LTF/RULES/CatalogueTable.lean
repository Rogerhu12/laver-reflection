import LTF.RULES.RawCatalogue
import LTF.RULES.ArchiveTable

/-! Interpret the strengthened compiled catalogue and the original
raw checker in the same actual finite table. The conclusion is a table
bit, not the unchanged global H6 Good predicate. -/
namespace LTF.RULES.CatalogueTable
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {h e p s cut t o c : M}

private theorem tautology (laws : Free.Laws cut t) (small : lt c cut)
    (taut : Free.Tautology c) : bit t c :=
  taut t (fun d low => laws d (lt_of_lt_of_le low (succ_le_of_lt small)))

theorem built (laws : Free.Laws cut t)
    (dist : CheckedRules.CheckedDistLaw cut t)
    (own : ArchiveTable.CheckedSelfLaw cut t)
    (checked : RawCatalogue.Built o c) (small : lt c cut) : bit t c := by
  cases checked with
  | k a b => exact tautology laws small (Free.tautK a b)
  | s a b c => exact tautology laws small (Free.tautS a b c)
  | contra a b => exact tautology laws small (Free.tautContra a b)
  | selfInst x a wf =>
    apply ((laws _ small (atom 4 x a)).2 a rfl).mpr
    exact own x a wf (lt_trans (Choice.leftSmall 3 (atom 4 x a) a) small)
  | dist x a b wa wb absent => exact dist x a b wa wb absent small

/-- This single table is chosen before either the raw or compiled
origin is inspected. Every source bit and every checked rule use it. -/
theorem complete (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, Free.Compatible p s cut e t ∧
      ∀ o c, (Runs B.Raw.logical (pair o c) (num 1) ∨ RawCatalogue.Built o c) →
        lt c cut → bit t c := by
  obtain ⟨t,table,_,dist,_,own,raw⟩ := ArchiveTable.checked old admitted cut
  refine ⟨t,table,?_⟩
  intro o c source small
  rcases source with direct | compiled
  · exact raw o c (LA2.Checker.splitLogical direct) small
  · exact built table.1 dist own compiled small

/-- The accepted-tape channel is the original one, including
nonstandard codes and the fixed Horn catalogue's actual premises. -/
theorem accepted (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, Free.Compatible p s cut e t ∧
      ∀ (ρ : Fin 8 → M) a tail i z,
        sat ρ (B.prfAt (.var 1) (.var 0)) →
        lt i (num 7) → ρ 1 = row a (one 0 (pair i z)) tail →
        lt (ρ 0) cut → ρ 0 = a ∧ bit t (ρ 0) := by
  obtain ⟨t,table,rules⟩ := complete old admitted cut
  refine ⟨t,table,?_⟩
  intro ρ a tail i z checked index shape small
  obtain ⟨equal,origin⟩ := RawCatalogue.source ρ checked a tail i z index shape
  exact ⟨equal,rules (pair i z) (ρ 0) origin small⟩

#print axioms built
#print axioms complete
#print axioms accepted
end LTF.RULES.CatalogueTable
