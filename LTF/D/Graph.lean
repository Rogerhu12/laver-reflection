import LTF.D.Image

/-! A small table code N realizes the image of the large table M
at every pair of arguments below h. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (var)
variable {n m : Nat} {Γ : Context n} {h M N a b : Term n}

def graph (h M N : Term n) : Form n :=
  below h (below h.lift (.ex (.and (.lt (var 0) h.lift.lift.lift)
    (.and (image h.lift.lift.lift M.lift.lift.lift (var 2) (var 1) (var 0))
      (C h.lift.lift.lift N.lift.lift.lift (var 2) (var 1) (var 0))))))

theorem graphSub (h M N : Term n) (σ : Laver.Arith.Sub n m) :
    (graph h M N).sub σ = graph (h.sub σ) (M.sub σ) (N.sub σ) := by
  simp only [graph, below, Form.ex, Form.and, Form.sub, imageSub, entrySub,
    Term.sub, upTerm] <;> rfl

theorem graphLift (h M N : Term n) :
    (graph h M N).lift = graph h.lift M.lift N.lift := by
  simp only [Form.lift, graphSub, shiftEq]

theorem shiftGraph (g : Proof Γ (graph h M N)) :
    Proof (raiseCtx Γ) (graph h.lift M.lift N.lift) := by
  rw [← graphLift]
  exact shiftProof g

theorem graphAt (g : Proof Γ (graph h M N)) (ha : Proof Γ (.lt a h)) (hb : Proof Γ (.lt b h)) :
    Proof Γ (.ex (.and (.lt (var 0) h.lift)
      (.and (image h.lift M.lift a.lift b.lift (var 0))
        (C h.lift N.lift a.lift b.lift (var 0))))) := by
  have row := specializeBelow g ha
  have k : Proof Γ (below h (.ex (.and (.lt (var 0) h.lift.lift)
      (.and (image h.lift.lift M.lift.lift a.lift.lift (var 1) (var 0))
        (C h.lift.lift N.lift.lift a.lift.lift (var 1) (var 0)))))) := by
    simp only [Form.inst, below, Form.ex, Form.and, Form.sub, imageSub, entrySub,
      Term.sub, upTerm, unplug] at row
    exact row
  have v := specializeBelow k hb
  simp only [Form.inst, Form.ex, Form.and, Form.sub, imageSub, entrySub,
    Term.sub, upTerm, unplug] at v
  exact v

end LTF.D.Internal.Step
