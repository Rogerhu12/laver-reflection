import LTF.HUGE.Transport

/-! Exactly two ordinary finite proof tapes suffice. The source ZFC
checker with the scheme disabled still requires formation, substitution,
the complete logic and the separation and replacement rows. -/
namespace LTF.HUGE.Finite
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Good Read)
open LTF.Transfer.Tapes (close)
open Rows

def SeedProof : Prop := TheoremAt plain (seedFormula : Nat)
def CollapseProof : Prop := TheoremAt plain (collapseFormula : Nat)

variable {M : Type} [Ops M] [IsPA M]

private theorem earlierRows {b l c : Nat}
    (g : Good (row plain) b l c) (i : Nat) :
    i < l → ∀ r, Read b c i r → Prov (row plain) (num r : M) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi r rd
    obtain ⟨v,dv,st⟩ := g.2.2 i hi
    have same : v = r := dv.unique rd
    subst v
    apply close (finite plain)
    refine (rowLift ?_ r).send st
    rintro x ⟨j,hj,read⟩
    exact ih j hj (Nat.lt_trans hj hi) x read

theorem copy {q : Nat} (p : TheoremAt plain q) :
    TheoremAt plain (num q : M) := by
  obtain ⟨b,l,c,g,i,hi,_,rd⟩ := p
  have h := earlierRows (M := M) g i hi _ rd
  rw [packLift,List.map_cons,List.map_nil] at h
  exact h

theorem seed : SeedProof ↔ Seed := by
  constructor
  · intro d A _ _
    rw [← seedLift]
    exact copy d
  · exact fun h => h Nat

theorem collapse : CollapseProof ↔ Collapse := by
  constructor
  · intro d A _ _
    rw [← collapseLift]
    exact copy d
  · exact fun h => h Nat

theorem compare (s : SeedProof) (c : CollapseProof) :
    Laver.Arith.PA (PureEquiv prfHuge Transfer.prfPlus) :=
  fixedComparison (seed.mp s) (collapse.mp c)

#print axioms copy
#print axioms seed
#print axioms collapse
#print axioms compare
end LTF.HUGE.Finite
