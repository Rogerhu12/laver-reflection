import LTF.TOP2.LanguageMergeSupply
import LTF.TOP2.LanguagePowerPaid

/-!
# T01 through T17 on the extensional reading

The first five counterexample labels are fixed at the zero valuation.
The original numerical history supplies K. The six names and their
boundary equation are in scope before the width is introduced.
Agreement at this precise cut and the critical run are separate.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.B (Fm)
open LTF.D.Internal.Supply (hide)
open FullInput (retained)

private theorem closedAt (fs : List Fm) (h : ∀ f ∈ fs, ∀ i, f.free i = false) :
    ∀ f ∈ additions fs, ∀ i, f.free i = false := by
  intro f hf
  have hit : f ∈ powerTest :: (matricesAt.map Collects.formula ++ fs) := hf
  rcases List.mem_cons.mp hit with e|rest
  · subst f
    exact powerClosed
  rcases List.mem_append.mp rest with test|other
  · exact TOP3.Command.Heredity.Expiry.Gather.closedAll matricesAt f test
  exact h f other

theorem withExtra (ss rs ps fs : List Fm) {n : Nat}
    (closed : ∀ f ∈ fs, ∀ i, f.free i = false) (paid : TOP3.Command.Heredity.Expiry.Added.Paid fs n) :
    Fixed.Front (display ss rs ps fs) fixedTerms retained :=
  chosen ss rs ps fs (closedAt fs closed)
    (TOP3.Command.Heredity.Expiry.Added.combine TOP3.Command.Heredity.Expiry.Power.paid
      (TOP3.Command.Heredity.Expiry.Added.combine
        (TOP3.Command.Heredity.Expiry.Gather.paidAll matricesAt) paid))

theorem firstSeventeen (ss rs ps : List Fm) :
    Fixed.Front (display ss rs ps []) fixedTerms retained :=
  withExtra ss rs ps [] (TOP3.Command.Heredity.Expiry.Gather.closedAll []) (TOP3.Command.Heredity.Expiry.Gather.paidAll [])

def actual := display [] [] [] []
def levelsAt := levels actual (fixedTerms 4)
def namesAt := Fixed.context actual fixedTerms retained

theorem actualFront : Fixed.Front actual fixedTerms retained :=
  firstSeventeen [] [] []

theorem actualTables : Interface.Components levelsAt namesAt := actualFront.tables

theorem T13 : Proof (Interface.widths levelsAt namesAt) (hide 15 3 (Interface.cut levelsAt)) :=
  actualTables.choose

theorem T14 : Proof (Interface.selected levelsAt namesAt) (Top.typedTables levelsAt) :=
  actualTables.typed

theorem T15 : Proof (Interface.selected levelsAt namesAt) (Top.syntaxSet levelsAt) :=
  actualTables.syntaxSet

theorem T16 : Proof (Interface.selected levelsAt namesAt) (Top.sourceTable levelsAt) :=
  actualTables.source

theorem T17 : Proof (Interface.selected levelsAt namesAt) (Top.targetTable levelsAt) :=
  actualTables.target

theorem build (agreement : Proof (Interface.selected levelsAt namesAt) (Top.agrees levelsAt))
    (run : Top.RunProof levelsAt namesAt) : Top.Construction levelsAt retained :=
  Fixed.build actualFront agreement run

#print axioms withExtra
#print axioms firstSeventeen
#print axioms actualFront
#print axioms actualTables
#print axioms T13
#print axioms T14
#print axioms T15
#print axioms T16
#print axioms T17
#print axioms build
end LTF.TOP2.Branch.Merge
