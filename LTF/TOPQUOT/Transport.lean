import LTF.TOPQUOT.Relational
import LTF.DESCENT.Tests

/-! Elementary maps descend through the same interpretation, without
requiring chosen representatives to commute with the map. The same
translation pulls back unary cuts at arbitrary assignment slots. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

def Slicing (w : World M X) :=
  ∀ P, w.Represented P → G.Slice w.mem P

namespace Presentation
variable {w : World M X} {T : Language} (D : Presentation w T Y)

theorem reassign (q e i : M) (x : X) :
    D.world.atSlot q e i (D.proj x) ↔ D.world.holds q (w.put e i x) := by
  apply D.agrees
  intro j
  change D.world.value (D.world.put e i (D.proj x)) j = D.proj (w.value (w.put e i x) j)
  by_cases eq : j = i
  · subst j
    rw [D.world.here,w.here]
  rw [D.world.other _ _ eq,w.other _ _ eq,D.value]

theorem slot {q : M} (wf : WF q) (e i : M) (x : X) :
    D.world.atSlot q e i (D.proj x) ↔ w.atSlot (T.code q) e i x :=
  (D.reassign q e i x).trans (D.transfer wf _)

theorem pull {P : Y → Prop} (h : D.world.Represented P) :
    w.Represented (fun x => P (D.proj x)) := by
  obtain ⟨q,e,i,wf,spec⟩ := h
  exact ⟨T.code q,e,i,T.formed wf,fun x => (D.slot wf e i x).symm.trans (spec _)⟩

variable {X' Y' : Type} {w' : World M X'} (F : Presentation w' T Y')
  {h : X → X'} {f : Y → Y'}

theorem carry (square : ∀ x, F.proj (h x) = f (D.proj x)) {e g : M}
    (a : Related w w' h e g) : Related D.world F.world f e g := by
  intro i
  rw [D.value,F.value,a i,square]

theorem lift (elem : Elementary w w' h)
    (square : ∀ x, F.proj (h x) = f (D.proj x)) : Elementary D.world F.world f where
  assignments e := by
    obtain ⟨g,a⟩ := elem.assignments e
    exact ⟨g,D.carry F square a⟩
  transfer := by
    intro q e g wf a
    obtain ⟨u,b⟩ := elem.assignments e
    have c := D.carry F square b
    have changeArg : F.world.holds q u ↔ F.world.holds q g :=
      F.agrees q (fun i => (c i).trans (a i).symm)
    exact (D.transfer wf e).trans ((elem.transfer (T.formed wf) b).trans
      ((F.transfer wf u).symm.trans changeArg))

end Presentation
#print axioms Presentation.pull
#print axioms Presentation.lift
end LTF.TOPQUOT
