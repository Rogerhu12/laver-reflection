import LTF.TOP2.LanguageShadowCommand
import LTF.TOP2.LanguageNested
import LTF.TOP2.BranchShadow
import LTF.TOP2.BranchShadowOmega

/-!
# The common address on the program with both short-object tests

This program has the original table matrices, arbitrary additional
lists, and three nested limits. The two extra positive tests also
force two distinct low objects with the same members. The result is
specific to programs charging these tests. It says nothing about
an arbitrary other choice of the signed model.
-/
namespace LTF.TOP2.Branch.FullInput.Nested
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.ArithGraph (InOmega)
open LTF.TOP3.Command.Heredity.Expiry
open InductiveRank (Bound LocalExt)
variable {M α : Type} [Ops M] [IsPA M]

def pairTests := [Short.formula,LTF.TOP3.Command.Heredity.Expiry.Shadow.formula]

private theorem testsClosed : ∀ a ∈ pairTests, ∀ i, a.free i = false := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h
  · exact Short.closed
  obtain rfl := List.mem_singleton.mp h
  exact LTF.TOP3.Command.Heredity.Expiry.Shadow.closed

theorem testsPaid : Added.Paid pairTests 15 :=
  Added.combine Short.paid LTF.TOP3.Command.Heredity.Expiry.Shadow.paid

def obstruction (r : α → α → Prop) :=
  (∀ t P, G.Limit r t → Bound r t P → ¬ LocalExt r t P) ∧
  (∀ l, G.Limit r l → ¬ ∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i)

private theorem blocksUpper {r : α → α → Prop} (block : obstruction r) : ¬ Upper r := by
  rintro ⟨l,_,_,left,_,above,_⟩
  exact block.2 l left above

theorem blocked (ss rs ps more : List Fm) (ρ : Fin 8 → M)
    (late : Late (check (Bill.program (axiomsAt (diagonal.body :: ss) rs) (tests ps)
      (roots (pairTests ++ more))) ρ)) :
    ∃ t : Traced (signal (stream ss rs ps (pairTests ++ more)) ρ) Equalities,
      Blocks.Nested (Equalities.mem t) ∧ G.Rows (Equalities.mem t) ∧
      TableSeparation (Equalities.mem t) ∧ obstruction (Equalities.mem t) ∧
      (∀ a ∈ more, Traced (signal (stream ss rs ps (pairTests ++ more)) ρ)
        (Positive Bill.origin a)) ∧
      ¬ signal (stream ss rs ps (pairTests ++ more)) ρ (address Common.goal Bill.origin) := by
  obtain ⟨t,blocks,_,_,rows,⟨e,empty⟩,law,extra,cert⟩ :=
    onBranch ss rs ps (pairTests ++ more) ρ late
  obtain ⟨a,b,powers⟩ :=
    FirstTwo.initial rows empty (Bill.closedValid Short.closed t (extra Short.formula (.head _)))
  have dup := LTF.TOP3.Command.Heredity.Expiry.Shadow.read
    (Bill.closedValid LTF.TOP3.Command.Heredity.Expiry.Shadow.closed t (extra _ (.tail _ (.head _)))) e
  have block : obstruction (Equalities.mem t) := by
    constructor
    · intro z P lim big extn
      obtain ⟨x,y,ne,same,short,cl⟩ := dup
      exact LTF.TOP2.Branch.Shadow.obstruction ⟨x,y,ne,same,short⟩ lim big extn
    intro l lim above
    exact LTF.TOP2.Branch.Shadow.noAbove dup powers lim above
  refine ⟨t,blocks,rows,fun q h => law _ (scheduled (diagonal.body :: ss) rs h),
    block,fun a ha => extra a (.tail _ (.tail _ ha)),?_⟩
  have signed : Traced (signal (stream ss rs ps (pairTests ++ more)) ρ)
      (fun k u => Signed k u Common.goal) :=
    cert.map (fun _ _ d => d.2.2.1 Common.goal (.head _))
  intro yes
  apply blocksUpper block
  exact (upperIff rows (law _ (diagonalPaid ss rs)) _).mp
    (((Equalities.atoms t).holds Common.goal signed Bill.origin).mp yes)

theorem cofinalPair (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (base ρ) I.Schedule.bad) :
    Late (check (Bill.program (axiomsAt (diagonal.body :: ss) rs) (tests ps) (roots pairTests)) ρ) :=
  extended ss rs ps pairTests testsClosed testsPaid ρ bad

theorem missesGoal (ss rs ps more : List Fm) (ρ : Fin 8 → M) :
    ¬ signal (stream ss rs ps (pairTests ++ more)) ρ (address Common.goal Bill.origin) := by
  intro yes
  have late := lateOfSignal (Bill.program (axiomsAt (diagonal.body :: ss) rs)
    (tests ps) (roots (pairTests ++ more))) ρ yes
  obtain ⟨_,_,_,_,_,_,no⟩ := blocked ss rs ps more ρ late
  exact no yes

#print axioms testsPaid
#print axioms blocked
#print axioms cofinalPair
#print axioms missesGoal
end LTF.TOP2.Branch.FullInput.Nested
