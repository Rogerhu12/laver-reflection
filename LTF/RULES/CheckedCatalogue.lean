import LTF.RULES.CheckedForcing
import LTF.RULES.RawCatalogue

/-! Both actual logical-checker channels are read by the same checked
table family. The fixed-rule channel uses RawCatalogue.Built, whose
self-instance and distribution constructors retain the numeral-ticket
WF and actual absence conclusions. No template-only catalogue input
is substituted for that strengthened source. -/
namespace LTF.RULES.CheckedCatalogue
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open Diagonal (atom)
open CheckedTables (Family)
variable {M : Type} [Ops M] [IsPA M]
variable {p s e k t o c : M}

private theorem tautology (table : Family p s e k t) (small : lt c k)
    (taut : Free.Tautology c) : bit t c :=
  taut t (fun d low => table.1.1 d (lt_of_lt_of_le low (succ_le_of_lt small)))

theorem built (table : Family p s e k t)
    (source : RawCatalogue.Built o c) (small : lt c k) : bit t c := by
  cases source with
  | k a b => exact tautology table small (Free.tautK a b)
  | s a b c => exact tautology table small (Free.tautS a b c)
  | contra a b => exact tautology table small (Free.tautContra a b)
  | selfInst x a formed =>
    have headSmall := lt_trans (Choice.leftSmall 3 (atom 4 x a) a) small
    apply ((table.1.1 _ small (atom 4 x a)).2 a rfl).mpr
    exact table.2.2.2.2.1 x a formed headSmall
  | dist x a b wa wb absent => exact table.2.2.1 x a b wa wb absent small

/-- The same tape row and conclusion pass through raw verification,
fixed-rule emission, and the splice exclusion in RawCatalogue.source. -/
theorem accepted (table : Family p s e k t)
    (ρ : Fin 8 → M) (passed : sat ρ (LTF.B.prfAt (.var 1) (.var 0)))
    {x suffix tag args : M} (logicalTag : lt tag (num 7))
    (shape : ρ 1 = row x (one 0 (pair tag args)) suffix)
    (small : lt (ρ 0) k) : bit t (ρ 0) := by
  obtain ⟨_,source⟩ := RawCatalogue.source ρ passed x suffix tag args logicalTag shape
  rcases source with raw | compiled
  · exact table.logical (LA2.Checker.splitLogical raw) small
  · exact built table compiled small

theorem rule (source : RawCatalogue.Built o c) :
    CheckedForcing.Forces p s c e True := by
  intro t table
  exact iff_of_true (built table.1 source (lt_succ_self c)) trivial

theorem acceptedRule
    (ρ : Fin 8 → M) (passed : sat ρ (LTF.B.prfAt (.var 1) (.var 0)))
    {x suffix tag args : M} (logicalTag : lt tag (num 7))
    (shape : ρ 1 = row x (one 0 (pair tag args)) suffix) :
    CheckedForcing.Forces p s (ρ 0) e True := by
  intro t table
  exact iff_of_true (accepted table.1 ρ passed logicalTag shape (lt_succ_self (ρ 0))) trivial

#print axioms built
#print axioms accepted
#print axioms rule
#print axioms acceptedRule
end LTF.RULES.CheckedCatalogue
