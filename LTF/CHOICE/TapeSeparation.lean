import LTF.CHOICE.Scope
import LTF.CHOICE.Collection
import LTF.TOP2.Quotient
import LTF.TOP2.TableCoding

namespace LTF.CHOICE.Base
open G B.Fm TOP2
variable {X Γ : Type} [Scope X Γ] {r : X → X → Prop}

private theorem testPure (p : B.Fm) (e : Γ → Nat → X)
    (d : ∀ i, SlotVar id (fun z => e z i)) : TypedPure r id (fun z => Holds r (e z) p) := by
  induction p generalizing Γ with
  | eq i j => exact .eq (d i) (d j)
  | mem i j => exact .mem (d i) (d j)
  | neg p ih => exact .neg (ih e d)
  | imp p q ih jh => exact .imp (ih e d) (jh e d)
  | all i p ih =>
    change TypedPure r id (fun z => ∀ x, Holds r (setAt (e z) i x) p)
    apply TypedPure.all
    apply ih (fun z : X × Γ => setAt (e z.2) i z.1)
    intro j
    by_cases h : j = i
    · simp only [setAt,if_pos h]
      exact .top
    simp only [setAt,if_neg h]
    exact .wk (d j)

theorem separationValid (A : Base r) (p : B.Fm) : B.Valid r (B.ZAx.sep p).form := by
  apply TOP2.Quotient.rawValidOfSlices p
  intro θ
  apply A.sep
  apply testPure p (fun x => setAt θ 0 x)
  intro i
  by_cases h : i = 0
  · simp only [setAt,if_pos h]
    exact .root
  simp only [setAt,if_neg h]
  exact .param (θ i)

theorem hasLanguage (A : Base r) {n C : X} (closed : Generated r n C) :
    ∃ F, Language r n F :=
  languageOfRow closed (languageRow (A.separationValid _) n C)

theorem hasTruth (A : Base r) {n F : X} (g : Language r n F) (V : X) :
    ∃ S, FullTable r n V F S :=
  fullTableOfRows g A.rows (Assignments.ofRows (fun {_ _} => A.ext _ _) A.rows A.power
    (mapsSliceOfSeparation (A.separationValid _) n V)) (tableCutsOfSeparation A.separationValid n V F)

#print axioms separationValid
#print axioms hasTruth
end LTF.CHOICE.Base
