import LTF.TOP2.BranchTwoHistory
import LTF.TOP2.LanguageNested

/-!
# Three infinite limit indices and two exact initial powers on one branch

All separation requests, both positive roots and the common signed
goal refer to the same signal. The last stage built here has index
two. Reaching the largest limit still needs the higher powers.
-/
namespace LTF.TOP2.Branch.FullInput.Nested
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.H6.Rank (Stage)
open LTF.TOP3.Command.Heredity.Expiry
open InductiveRank (Bound LocalExt)
open FirstTwo (edges Initial)
variable {M α : Type} [Ops M] [IsPA M]

def segment (r : α → α → Prop) :=
  ∃ e a t P, Initial r e a t ∧ Bound r t P ∧ LocalExt r t P ∧ Stage r t t

def withPowers (ss rs ps : List Fm) : Form 9 :=
  stream (edges.body :: ss) rs ps [Short.formula]

private theorem edgePaid (ss rs : List Fm) :
    B.ZAx.sep edges.body ∈ axiomsAt (diagonal.body :: edges.body :: ss) rs := by
  have inner : edges.body ∈ Bill.flatten :: (tableMatrices ++ (diagonal.body :: edges.body :: ss)) :=
    .tail _ (List.mem_append.mpr (.inr (.tail _ (.head _))))
  have test : edges.body ∈ Bill.queries
      (Bill.flatten :: (tableMatrices ++ (diagonal.body :: edges.body :: ss))) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ inner)))))
  exact .tail _ (.tail _ (.tail _ (List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨_,test,rfl⟩)))))

theorem produce (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (base ρ) I.Schedule.bad) :
    ∃ t : Traced (signal (withPowers ss rs ps) ρ) Equalities,
      Blocks.Nested (Equalities.mem t) ∧ segment (Equalities.mem t) ∧
      G.Rows (Equalities.mem t) ∧ TableSeparation (Equalities.mem t) ∧
      Traced (signal (withPowers ss rs ps) ρ)
        (Bill.Evidence (axiomsAt (diagonal.body :: edges.body :: ss) rs) (tests ps)) := by
  have all : ∀ q ∈ [Short.formula], ∀ i, q.free i = false := by
    intro q h
    have eq : q = Short.formula := List.mem_singleton.mp h
    rw [eq]
    exact Short.closed
  have late := extended (edges.body :: ss) rs ps [Short.formula] all Short.paid ρ bad
  obtain ⟨t,blocks,_,_,rows,⟨e,empty⟩,law,extra,cert⟩ :=
    onBranch (edges.body :: ss) rs ps [Short.formula] ρ late
  obtain ⟨a,b,powers⟩ := FirstTwo.initial rows empty (Bill.closedValid Short.closed t (extra Short.formula (.head _)))
  obtain ⟨P,upper,extn⟩ := powers.pairBound rows (law _ (edgePaid ss rs))
  have rank := powers.history rows (law _ (diagonalPaid (edges.body :: ss) rs))
  exact ⟨t,blocks,⟨e,a,b,P,powers,upper,extn,rank⟩,rows,
    fun q h => law _ (scheduled (diagonal.body :: edges.body :: ss) rs h),cert⟩

#print axioms produce
end LTF.TOP2.Branch.FullInput.Nested
