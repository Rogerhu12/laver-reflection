import LTF.TOPQUOT.Filter

/-! The good-subrow operation commutes with the elementary shift.
Subset closure, stated inside the unfiltered structure, also moves
with its parameter. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.TOP2 (Describes)
namespace Well

def fullTest : Describes 1 (fun _ r v => FullSub r (v 0)) := by
  unfold FullSub G.Sub
  apply Describes.all
  apply Describes.imp
  · exact .mem 1 0
  apply Describes.all
  apply Describes.imp
  · apply Describes.all
    exact .imp (.mem 3 2) (.mem 3 1)
  exact .mem 2 0

def filterTest : Describes 2 (fun _ r v =>
    ∀ z, r z (v 1) ↔ r z (v 0) ∧ G.W r z) := by
  apply Describes.all
  exact .iff' (.mem 2 1) (.both (.mem 2 0) (good 2))

section
variable {w : World M X} {h : X → X} (elem : Elementary w w h)
include elem

theorem movesFull (a : X) : FullSub w.mem a ↔ FullSub w.mem (h a) :=
  (fullTest.eval X w.mem (fun _ => a)).symm.trans
    ((fixed elem fullTest.code.body (fun _ => a)).trans
      (fullTest.eval X w.mem (h ∘ (fun _ => a))))

theorem movesFilter (a x : X) :
    Data.Keeps (w := w) a x ↔ Data.Keeps (w := w) (h a) (h x) := by
  let θ := fun i : Nat => if i = 0 then a else x
  exact (filterTest.eval X w.mem θ).symm.trans
    ((fixed elem filterTest.code.body θ).trans (filterTest.eval X w.mem (h ∘ θ)))

end

namespace Data
variable {w : World M X} {h : X → X} (L : Data w)

include L in
theorem uniqueKeep {a x : X} (s : Slicing w) (m : Keeps (w := w) a x) :
    x = (keep s a).val :=
  L.ext _ _ (fun z => (m z).trans (keeps s a z).symm)

theorem commutes (s : Slicing w) (elem : Elementary w w h) (a : X) :
    L.view.induced h (keep s a) = keep s (h a) := by
  have e := L.uniqueKeep s ((movesFilter elem _ _).mp (keeps s a))
  calc
    L.view.induced h (keep s a) =
        L.view.induced h (L.view.proj (keep s a).val) :=
      congrArg _ (L.old _).symm
    _ = L.proj (h (keep s a).val) := (L.view.square elem _).symm
    _ = keep s (h a) := by rw [e,L.old]

theorem advance (s : Slicing w) (power : PowerRows w.mem) (elem : Elementary w w h)
    {a : X} (seg : Segment w a) (m : w.mem a (h a)) :
    L.world.mem (keep s a) (L.view.induced h (keep s a)) := by
  rw [L.commutes s elem]
  exact L.lower s ((movesFull elem a).mp (seg.full power)) m

#print axioms commutes
#print axioms advance
end Data
end Well
end LTF.TOPQUOT
