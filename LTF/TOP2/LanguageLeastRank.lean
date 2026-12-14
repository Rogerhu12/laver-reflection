import LTF.TOP2.BranchLeastStage
import LTF.TOP2.LanguageUpper

/-!
# Positive common root from a one-sided bound on the same table

The three extra separation instances are inserted before selecting
the graded branch. The remaining relation P only has to overestimate
the rank recursion. Local extensionality concerns its last column,
and no well-foundedness is assumed of the ambient order.
-/
namespace LTF.TOP2.Branch.FullInput
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open LTF.B.ArithGraph (InOmega)
open LTF.TOP3.Command.Heredity.Expiry (extras stageCutsOn)
open Bill (queries flatten program)
open InductiveRank (Bound LocalExt matrices)
variable {M α : Type} [Ops M] [IsPA M]

def Overestimate (r : α → α → Prop) :=
  ∃ l t P, G.Limit r l ∧ G.Limit r t ∧
    (∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) ∧ r l t ∧
    Bound r t P ∧ LocalExt r t P

theorem paidBelow (ss rs : List Fm) {q : Fm} (h : q ∈ ss) :
    ZAx.sep q ∈ axiomsAt (diagonal.body :: ss) rs := by
  have inner : q ∈ flatten :: (tableMatrices ++ (diagonal.body :: ss)) :=
    .tail _ (List.mem_append.mpr (.inr (.tail _ h)))
  have test : q ∈ queries (flatten :: (tableMatrices ++ (diagonal.body :: ss))) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ inner)))))
  exact .tail _ (.tail _ (.tail _ (List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨_,test,rfl⟩)))))

theorem hitOfBound (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (t : Traced (signal (wire (matrices ++ ss) rs ps) ρ) Equalities)
    (supply : Overestimate (Equalities.mem t)) :
    sat ρ (hit (matrices ++ ss) rs ps) := by
  let sep := matrices ++ ss
  have late := lateOfSignal (program (axiomsAt (diagonal.body :: sep) rs) (tests ps) extras)
    ρ (Equalities.reflAt t (num 0))
  obtain ⟨_,_,_,rows,_,_,law,cert⟩ :=
    stageCutsOn (tableMatrices ++ (diagonal.body :: sep)) rs (tests ps) ρ late
  have no : Traced (signal (wire sep rs ps) ρ) AcyclicPair := cert.map (fun _ _ d => d.2.1)
  have paid : ∀ p ∈ matrices, B.Valid (Equalities.mem t) (ZAx.sep p).form :=
    fun p hp => law _ (paidBelow sep rs (List.mem_append_left ss hp))
  obtain ⟨l,b,P,left,right,above,order,big,extn⟩ := supply
  have irr : ¬ Equalities.mem t b b := fun e => (Equalities.atoms t).asymm no e e
  obtain ⟨W,stage⟩ := InductiveRank.stage rows right.1.1 irr big extn paid
  exact (hitIff sep rs ps ρ t).mpr ⟨l,b,W,left,right,above,order,stage⟩

#print axioms paidBelow
#print axioms hitOfBound
end LTF.TOP2.Branch.FullInput
