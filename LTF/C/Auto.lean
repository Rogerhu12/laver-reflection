import LTF.C.Pure
namespace LTF.C.World.Ctx

theorem down {U I : Type} {W : World U} {c : Ctx W I} {x : I × U → U} (h : c.Var (fun i => x (i,W.empty))) (e : ∀ i, x (i.1,W.empty) = x i) : c.up.Var x := by
  have d := h.old
  simpa only [e] using d

macro "dvar" : tactic => `(tactic| (first | assumption | apply new | apply down <;> try exact fun _ => rfl))
macro "defstep" : tactic => `(tactic| (first
  | apply D.conj
  | apply D.disj
  | apply D.iff
  | apply D.neg
  | apply D.imp
  | apply ex
  | apply all
  | apply exMem
  | apply allMem
  | apply pm
  | apply pair
  | apply mem
  | apply eq
  | dvar))

variable {U I : Type} {W : World U} {c : Ctx W I} {x y : I → U}
example (u : c.Var x) (v : c.Var y) : c.D (fun i =>
    ∀ a, W.mem a (x i) → ∃ b, W.mem b (y i) ∧
      ∃ z, W.InV (c.height i) z ∧ (W.mem (W.pair a b) z ↔ W.mem b (x i))) := by
  repeat' defstep
end LTF.C.World.Ctx
