import LTF.CHOICE.LiftConnectives
import LTF.CHOICE.CollapsePure

/-! Uniform forcing templates for ordered pairs, function graphs and
injections. The coordinates of the four parameters of the collapse
test are names in the particular ground model. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X Γ Δ : Type} {r : X → X → Prop} {S : Panel X Γ}

open Collapse
namespace Uniform
variable {x y z : Γ → X}

theorem old (h : S.Coord x) : S.add.Coord (fun e => x e.2) := S.old h

theorem double (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => Double C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold Double
  apply all
  exact (mem S.first (old c)).iff' ((eq S.first (old a)).either (eq S.first (old b)))

theorem op (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => OP C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold OP
  apply ex
  apply ex
  exact (double (old (old a)) (old (old a)) (old S.first)).both
    ((double (old (old a)) (old (old b)) S.add.first).both
      (double (old S.first) S.add.first (old (old c))))

theorem reads (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => Reads C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold Reads
  apply ex
  exact (mem S.first (old a)).both (op (old b) (old c) S.first)

theorem maps (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => MapsTo C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold MapsTo
  apply both
  · apply all
    apply imp (mem S.first (old a))
    apply ex
    apply ex
    exact (mem (old S.add.first) (old (old (old b)))).both
      (op (old S.add.first) S.add.add.first (old (old S.first)))
  apply both
  · apply all
    apply imp (mem S.first (old b))
    apply ex
    apply both (reads (old (old a)) (old S.first) S.add.first)
    apply all
    exact (reads (old (old (old a))) (old (old S.first)) S.add.add.first).imp
      (eq S.add.add.first (old S.add.first))
  apply all
  apply all
  exact (reads (old (old a)) (old S.first) S.add.first).imp
    (mem S.add.first (old (old c)))

theorem injects (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => Injects C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold Injects
  apply both (maps a b c)
  apply all
  apply all
  apply all
  exact (reads (old (old (old a))) (old (old S.first)) S.add.add.first).imp
    ((reads (old (old (old a))) (old S.add.first) S.add.add.first).imp
      (eq (old (old S.first)) (old S.add.first)))

end Uniform
#print axioms Uniform.injects
end LTF.CHOICE.Lift
