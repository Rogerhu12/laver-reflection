import LTF.TOP2.Update
import LTF.H6.Rank

/-!
# The set of assignments at an arbitrary internal width

First bound every ordered pair from n to V in one set. Every assignment
is a subset of this bound, so one ambient power set and one separation
collect all assignment graphs. The width remains an object throughout;
no external finiteness or choice of one assignment per formula is used.
-/
namespace LTF.TOP2.Assignments
open LTF.B.ArithGraph (Pair Entry)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {n V B P s : α}

/-- The actual power-set equation, with its full ambient subset test. -/
def Power (r : α → α → Prop) (B P : α) :=
  ∀ s, r s P ↔ SubsetOf r s B

/-- Every existing pair with the required endpoints lies in the bound. -/
def PairBox (r : α → α → Prop) (n V B : α) :=
  ∀ i y, r i n → r y V → ∀ p, Pair r p i y → r p B

theorem pairBox (ext : Update.SetExt r) (rows : G.Rows r) (n V : α) :
    ∃ B, PairBox r n V B := by
  obtain ⟨t,nt,vt,closed⟩ := rows.common n V
  obtain ⟨B,box⟩ := rows.box t
  refine ⟨B,?_⟩
  intro i y hi hy p hp
  obtain ⟨q,hq,pair⟩ := box i y (closed n nt i hi) (closed V vt y hy)
  exact (Update.pair_unique ext hp pair).symm ▸ hq

theorem subset_of_maps (box : PairBox r n V B) (maps : Maps r s n V) :
    SubsetOf r s B := by
  intro w hw
  obtain ⟨i,y,hi,pair⟩ := maps.1.1 w hw
  exact box i y hi (maps.2 i y ⟨w,hw,pair⟩) w pair

/-- This separation is exactly the graph-assignment predicate inside
the power set. Its bound is proved sufficient for every assignment. -/
theorem ofPower (box : PairBox r n V B) (power : Power r B P)
    (cut : G.Row r (fun s => r s P ∧ Maps r s n V)) :
    G.Row r (fun s => Maps r s n V) := by
  obtain ⟨A,row⟩ := cut
  refine ⟨A,fun s => (row s).trans ?_⟩
  exact ⟨And.right,fun maps => ⟨(power s).mpr (subset_of_maps box maps),maps⟩⟩

theorem ofRows (ext : Update.SetExt r) (rows : G.Rows r)
    (powers : ∀ B, G.Row r (fun s => SubsetOf r s B))
    (cut : G.Slice r (fun s => Maps r s n V)) :
    G.Row r (fun s => Maps r s n V) := by
  obtain ⟨B,box⟩ := pairBox ext rows n V
  obtain ⟨P,power⟩ := powers B
  exact ofPower box power (cut P)

/-- The two collections use the same internal width object. -/
theorem both (ext : Update.SetExt r) (rows : G.Rows r)
    (powers : ∀ B, G.Row r (fun s => SubsetOf r s B)) (n V W : α)
    (left : G.Slice r (fun s => Maps r s n V))
    (right : G.Slice r (fun s => Maps r s n W)) :
    ∃ A C, (∀ s, r s A ↔ Maps r s n V) ∧ (∀ t, r t C ↔ Maps r t n W) := by
  obtain ⟨A,hA⟩ := ofRows ext rows powers left
  obtain ⟨C,hC⟩ := ofRows ext rows powers right
  exact ⟨A,C,hA,hC⟩

#print axioms pairBox
#print axioms ofPower
#print axioms ofRows
#print axioms both
end LTF.TOP2.Assignments
