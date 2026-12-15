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

theorem old2 (a : S.Coord x) : S.add.add.Coord (fun e => x e.2.2) := by
  intro Δ instScope f h
  exact a h.2.2

theorem old3 (a : S.Coord x) : S.add.add.add.Coord (fun e => x e.2.2.2) := by
  intro Δ instScope f h
  exact a h.2.2.2

theorem old4 (a : S.Coord x) : S.add.add.add.add.Coord (fun e => x e.2.2.2.2) := by
  intro Δ instScope f h
  exact a h.2.2.2.2

theorem double (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => Double C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold Double
  apply all
  exact (mem S.first (old (S := S) (x := z) c)).iff' ((eq S.first (old (S := S) (x := x) a)).either (eq S.first (old (S := S) (x := y) b)))

theorem op (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => OP C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold OP
  apply ex
  apply ex
  exact (double (old2 (S := S) (x := x) a) (old2 (S := S) (x := x) a) (old (S := S.add) (x := Prod.fst) S.first)).both
    ((double (old2 (S := S) (x := x) a) (old2 (S := S) (x := y) b) S.add.first).both
      (double (old (S := S.add) (x := Prod.fst) S.first) S.add.first (old2 (S := S) (x := z) c)))

theorem reads (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => Reads C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold Reads
  apply ex
  exact (mem S.first (old (S := S) (x := x) a)).both (op (old (S := S) (x := y) b) (old (S := S) (x := z) c) S.first)

theorem maps (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => MapsTo C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold MapsTo
  apply both
  · apply all
    apply imp (mem S.first (old (S := S) (x := x) a))
    apply ex
    apply ex
    exact (mem (old (S := S.add.add) (x := Prod.fst) S.add.first) (old3 (S := S) (x := y) b)).both
      (op (old (S := S.add.add) (x := Prod.fst) S.add.first) S.add.add.first (old2 (S := S.add) (x := Prod.fst) S.first))
  apply both
  · apply all
    apply imp (mem S.first (old (S := S) (x := y) b))
    apply ex
    apply both (reads (old2 (S := S) (x := x) a) (old (S := S.add) (x := Prod.fst) S.first) S.add.first)
    apply all
    exact (reads (old3 (S := S) (x := x) a) (old2 (S := S.add) (x := Prod.fst) S.first) S.add.add.first).imp
      (eq S.add.add.first (old (S := S.add.add) (x := Prod.fst) S.add.first))
  apply all
  apply all
  exact (reads (old2 (S := S) (x := x) a) (old (S := S.add) (x := Prod.fst) S.first) S.add.first).imp
    (mem S.add.first (old2 (S := S) (x := z) c))

theorem injects (a : S.Coord x) (b : S.Coord y) (c : S.Coord z) :
    Uniform r S (fun C e => Injects C.mem (C.eval (x e)) (C.eval (y e)) (C.eval (z e))) := by
  unfold Injects
  apply both (maps a b c)
  apply all
  apply all
  apply all
  exact (reads (old3 (S := S) (x := x) a) (old2 (S := S.add) (x := Prod.fst) S.first) S.add.add.first).imp
    ((reads (old3 (S := S) (x := x) a) (old (S := S.add.add) (x := Prod.fst) S.add.first) S.add.add.first).imp
      (eq (old2 (S := S.add) (x := Prod.fst) S.first) (old (S := S.add.add) (x := Prod.fst) S.add.first)))

end Uniform
#print axioms Uniform.injects
end LTF.CHOICE.Lift
