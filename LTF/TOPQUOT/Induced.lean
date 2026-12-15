import LTF.TOPQUOT.Standard
import LTF.TOPQUOT.WellSets

/-! Push an elementary self-map through the projection. Compatibility
with every identification follows from the single equality test. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

namespace Presentation
variable {w : World M X} {T : Language} (D : Presentation w T Y) {h : X → X}

theorem preserves (u : Elementary w w h) (x y : X) :
    D.proj x = D.proj y ↔ D.proj (h x) = D.proj (h y) := by
  let e := w.put (w.put (num 0) (num 0) x) (num 1) y
  obtain ⟨f,r⟩ := u.assignments e
  have m := u.transfer (wfNumeral T.eqTest.direct) r
  rw [D.eqRead.1,D.eqRead.1,r (num 0),r (num 1)] at m
  have ne : (num 0 : M) ≠ num 1 := fun b => Nat.zero_ne_one (num_inj.mp b)
  unfold e at m
  rwa [w.here,w.other _ _ ne,w.here] at m

noncomputable def induced (h : X → X) (y : Y) : Y :=
  D.proj (h (D.sectionOf y))

theorem square (u : Elementary w w h) (x : X) :
    D.proj (h x) = D.induced h (D.proj x) :=
  (D.preserves u x (D.sectionOf (D.proj x))).mp (D.section_eq _).symm

theorem pushes (u : Elementary w w h) :
    Elementary D.world D.world (D.induced h) :=
  D.lift D u (D.square u)

end Presentation

section
variable {w : World M X} {h : X → X}

theorem movesMem (elem : Elementary w w h) (x y : X) :
    w.mem x y ↔ w.mem (h x) (h y) :=
  fixed elem (.mem 0 1) (fun i => if i = 0 then x else y)

theorem movesGood (elem : Elementary w w h) (x : X) :
    G.W w.mem x ↔ G.W w.mem (h x) := by
  let t := Well.good (m := 1) 0
  let θ := fun _ : Nat => x
  exact (t.eval X w.mem θ).symm.trans ((fixed elem t.code.body θ).trans
    (t.eval X w.mem (h ∘ θ)))

end
#print axioms Presentation.pushes
#print axioms movesGood
end LTF.TOPQUOT
