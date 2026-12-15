import LTF.TOPQUOT.Transport
import LTF.TOP2.BranchMergeCuts

/-! The five scan matrices are all represented at the same slot in
one world. Only the parameter denoting the cover varies. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.TOP2 LTF.TOP2.Branch.Merge

theorem scan {w : World M X} (s : Slicing w) (Q : Relation)
    (d : Describes 2 (fun A r v => G.Scan r (G.Trim r (v 1) (Q A r)) (v 0))) :
    Test w.mem (Q X w.mem) := by
  intro t
  apply s
  let e := w.put (num 0) (num 1) t
  refine ⟨num d.code.body.code,e,num 0,wfNumeral _,?_⟩
  intro x
  unfold World.atSlot
  apply (w.standard _ _).trans
  apply (d.eval X w.mem _).trans
  change G.Scan w.mem (G.Trim w.mem (w.value (w.put e (num 0) x) (num 1))
    (Q X w.mem)) (w.value (w.put e (num 0) x) (num 0)) ↔ _
  have ne : (num 1 : M) ≠ num 0 := fun h => Nat.one_ne_zero (num_inj.mp h)
  rw [w.here,w.other _ _ ne]
  unfold e
  rw [w.here]

theorem mergeBase {w : World M X} (s : Slicing w) (rows : G.Rows w.mem)
    (a : ∀ x y, w.mem x y → ¬ w.mem y x) : Base w.mem :=
  ⟨rows,a,
   scan s (fun _ r => G.MatchRow r (Same r)) view,
   scan s (fun _ r x y => Same r y x) TOP2.Branch.Merge.flip,
   scan s (fun _ r => Composes r) comp,
   scan s (fun _ r => NoPath r) path,
   scan s (fun _ r => Avoids r) avoid⟩

#print axioms mergeBase
end LTF.TOPQUOT
