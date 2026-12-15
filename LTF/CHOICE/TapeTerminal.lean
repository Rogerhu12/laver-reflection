import LTF.CHOICE.CollapseValid
import LTF.CHOICE.CollapseFrameEnd
import LTF.CHOICE.TapeEndpoint
import LTF.CHOICE.LiftPadded

namespace LTF.CHOICE.Syntax.Build
open G A.Model DESCENT Lift
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {S t : X}

theorem totalGeneric (U : Build w.mem S t) (B : Base w.mem)
    {a b : Sites w.mem U.D.tail} (l : w.mem a.val b.val)
    (image : (U.F.side a).Cond → (U.F.side b).Cond)
    (master : ∃ q, Lift.Aligned (U.F.between U.limits (a := a) (b := b) l) image q) :
    ∃ G, U.L.Context G ∧ Definable (Lift.Trace w G) ∧
      ∀ x, (U.F.atCut U.limits a).project G x → (U.F.atCut U.limits b).project G (image x) := by
  obtain ⟨q,h⟩ := master
  let p := U.F.padAt U.limits b q
  obtain ⟨G,g,k,d⟩ := GroundCode.through w U.L p
  have J : U.L.Context G := ⟨B.rows,B.sep,g⟩
  have D := U.F.atContext U.limits B J b
  have member : (U.F.atCut U.limits b).project G q := by
    refine ⟨p,k,?_⟩
    change (U.F.side b).order.le (U.F.toFamily.cut b ((U.F.starter U.limits).pad b q)) q
    rw [(U.F.starter U.limits).cutPad]
    exact (U.F.side b).order.refl q
  obtain ⟨_,store⟩ := U.F.betweenStored U.limits (a := a) (b := b) l
  refine ⟨G,J,traceDef (G := G) p d,?_⟩
  rw [U.F.betweenProject U.limits (a := a) (b := b) l G]
  exact (groundLift D.gen B.sep store h member).2

theorem atStage {r : X → X → Prop} {U : Build r S t} {B : Base r}
    {G : U.L.Cond → Prop} {J : U.L.Context G} (a : Sites r U.D.tail)
    (h : U.F.Stabilizes U.limits B J a.val) :
    Through.Endpoint (U.F.atContext U.limits B J a) B J a.val :=
  Through.endpoint (U.F.atIncSpec U.limits B J a) h.result.1 (h.atEndpoint a.property)

#print axioms totalGeneric
#print axioms atStage
end LTF.CHOICE.Syntax.Build
