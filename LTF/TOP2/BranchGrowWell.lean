import LTF.TOP2.BranchGrowBound

/-!
# A least counterexample argument on represented well orders

The bad indices are those lacking any bound. A single fixed
separation suffices to obtain a minimal bad index if one exists.
-/
namespace LTF.TOP2.Branch.Grow
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open InductiveRank (Bound bound holdsBound)
variable {α : Type} {r : α → α → Prop} {t : α}

def failure : Scoped 1 := neg (existsF (bound 0 1))

private theorem atFailure {θ : Nat → α} :
    Holds r θ failure.body ↔ ¬ ∃ P, Bound r (θ 0) P := by
  change (¬ Holds r θ (existsF (bound (m := 2) 0 1)).body) ↔ _
  simp only [holds_ex,holdsBound]
  <;> rfl

theorem boundAt (rows : G.Rows r) (power : Power r) (col : Collects r gather)
    (cut : B.Valid r (B.ZAx.sep keep.body).form)
    (bad : B.Valid r (B.ZAx.sep failure.body).form)
    (irr : ∀ x, ¬ r x x) (ord : G.Ordinal r t) (wf : G.W r t) :
    ∃ P, Bound r t P := by
  let F := fun i => ¬ ∃ P, Bound r i P
  have sep : G.Slice r F := by
    intro D
    obtain ⟨S,row⟩ := separate (p := failure.body) bad (fun _ => t) D
    exact ⟨S,fun x => (row x).trans (and_congr Iff.rfl
      (atFailure (r := r) (θ := setAt (fun _ => t) 0 x)))⟩
  apply advance rows power col cut ord (irr t)
  intro i hi
  apply Classical.byContradiction
  intro no
  obtain ⟨D,part⟩ := sep t
  have di := (part i).mpr ⟨hi,no⟩
  apply wf.down hi rows
  refine ⟨D,di,?_⟩
  intro j hj
  obtain ⟨jt,miss⟩ := (part j).mp hj
  apply Classical.byContradiction
  intro out
  apply miss
  apply advance rows power col cut (ord.down jt) (irr j)
  intro k kj
  exact Classical.byContradiction
    (fun absent => out ⟨k,(part k).mpr ⟨ord.1 j jt k kj,absent⟩,kj⟩)

#print axioms boundAt
end LTF.TOP2.Branch.Grow
