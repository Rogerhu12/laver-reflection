import LTF.TOP2.LanguageGatherPaid

/-!
# A finite list of collection instances on a single branch

Combine the time bounds before the trial. The reading of every
matrix afterwards uses the same equality and membership decisions.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Gather
open LTF.A.Model
open LTF.B (Fm)
open LTF.TOP2.Branch (Collects Equalities Traced Positive)
open LTF.TOP2.Branch.Bill (closedValid origin)

def cost : List Fm → Nat
  | [] => 0
  | f :: fs => max (13 + B.ZFHelpers.span (Collects.body f)) (cost fs)

theorem paidAll (fs : List Fm) : Added.Paid (fs.map Collects.formula) (cost fs) := by
  induction fs with
  | nil =>
    intro M _ _ s t h b k v d H X l T P raw rank g p c hi tbl logic _ budget a ha
    exact (List.not_mem_nil ha).elim
  | cons f fs ih =>
    exact Added.combine (paid f) ih

theorem closedAll (fs : List Fm) :
    ∀ a ∈ fs.map Collects.formula, ∀ i, a.free i = false := by
  intro a h
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
  exact Collects.closed f

theorem readAll {M : Type} [Ops M] [IsPA M] {v : M → Prop}
    (fs : List Fm) (t : Traced v Equalities)
    (extra : ∀ a ∈ fs.map Collects.formula, Traced v (Positive origin a)) :
    ∀ f ∈ fs, Collects (Equalities.mem t) f := by
  intro f hf
  exact Collects.read (closedValid (Collects.closed f) t
    (extra _ (List.mem_map.mpr ⟨f,hf,rfl⟩)))

#print axioms paidAll
#print axioms closedAll
#print axioms readAll
end LTF.TOP3.Command.Heredity.Expiry.Gather
