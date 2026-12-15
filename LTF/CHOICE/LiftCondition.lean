import LTF.CHOICE.LiftTemplates

/-! One forcing formula for the collapse condition, valid across
all prefix orders and all filters. Every parameter is a name. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X Γ Δ : Type} {r : X → X → Prop} {S : Panel X Γ}

open Collapse
namespace Uniform
variable {d k l t : Γ → X}

theorem located (a : S.Coord t) (b : S.Coord k) :
    Uniform r S (fun C e => Located C.mem (C.eval (t e)) (C.eval (k e))) := by
  unfold Located
  apply ex
  exact reads (old a) (old b) S.first

theorem small (a : S.Coord d) (b : S.Coord k) (c : S.Coord t) :
    Uniform r S (fun C e => Small C.mem (C.eval (d e)) (C.eval (k e)) (C.eval (t e))) := by
  unfold Small
  apply all
  apply imp (injects S.first (old a) (old b))
  apply ex
  apply both (mem S.add.first (old (old a)))
  apply all
  apply all
  exact (reads (old (old (old S.first))) (old S.add.add.first) S.add.add.add.first).imp
    ((located (old (old (old (old c)))) S.add.add.add.first).imp
      (mem (old S.add.add.first) (old (old S.add.first))))

theorem compatible (a : S.Coord t) :
    Uniform r S (fun C e => Compatible C.mem (C.eval (t e)) (C.eval (t e))) := by
  unfold Compatible
  apply all
  apply all
  apply all
  exact (reads (old (old (old a))) (old (old S.first)) (old S.add.first)).imp
    ((reads (old (old (old a))) (old (old S.first)) S.add.add.first).imp
      (eq (old S.add.first) S.add.add.first))

theorem typed (a : S.Coord k) (b : S.Coord l) (c : S.Coord t) :
    Uniform r S (fun C e => ∀ p, C.mem p (C.eval (t e)) →
      ∃ x y, C.mem x (C.eval (k e)) ∧ Reads C.mem (C.eval (l e)) x y ∧ OP C.mem x y p) := by
  apply all
  apply imp (mem S.first (old c))
  apply ex
  apply ex
  exact (mem (old S.add.first) (old (old (old a)))).both
    ((reads (old (old (old b))) (old S.add.first) S.add.add.first).both
      (op (old S.add.first) S.add.add.first (old (old S.first))))

theorem condition (a : S.Coord d) (b : S.Coord k) (c : S.Coord l) (v : S.Coord t) :
    Uniform r S (fun C e => Condition C.mem (C.eval (d e)) (C.eval (k e))
      (C.eval (l e)) (C.eval (t e))) := by
  apply ((typed (r := r) b c v).both ((compatible v).both (small a b v))).congr
  intro P H C e
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.typed,h.one,h.small⟩⟩

end Uniform

abbrev Quad (X : Type) := X × X × X × X
def quad (X : Type) : Panel X (Quad X) := (Panel.single X).add.add.add

theorem conditionFormula (r : X → X → Prop) :
    Uniform r (quad X) (fun C e => Condition C.mem (C.eval e.2.2.2)
      (C.eval e.2.2.1) (C.eval e.2.1) (C.eval e.1)) :=
  Uniform.condition (Uniform.old (Uniform.old (Uniform.old Panel.root)))
    (Uniform.old (Uniform.old (Panel.single X).first))
    (Uniform.old (Panel.single X).add.first) (Panel.single X).add.add.first

#print axioms conditionFormula
end LTF.CHOICE.Lift
