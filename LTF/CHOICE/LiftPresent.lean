import LTF.CHOICE.LiftReduced
import LTF.CHOICE.LiftWindowEnd
import LTF.CHOICE.CodeSafe

/-! A presentation computed in the prefix model is sufficient.
Filter equality need not hold by definition. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}

open Collapse

theorem realizationOfReduction (e : Stored π cut) (C : P.Context H) (S : Base r)
    (J : L.Context G) (proj : H = π.project G) {i : C.Universe → J.Universe}
    (initial : Initial C.mem J.mem i) (check : ∀ x, i (C.check S x) = J.check S x)
    (Q : Poset C.mem) (reduce : ∀ R : Residual π C S, Nonempty (Reduction R.tail Q)) :
    ∃ (U : Q.Cond → Prop) (E : Q.Context U) (j : E.Universe → J.Universe),
      Initial E.mem J.mem j ∧ (∀ y, ∃ x, j x = y) ∧ ∀ x, j (E.check (C.base S) x) = i x := by
  subst H
  obtain ⟨R⟩ := residual e C S
  obtain ⟨D⟩ := reduce R
  let V := R.context e J.gen
  let E := D.context (C.base S) V
  obtain ⟨k,n,b,w⟩ := R.realizationAt initial check V
  obtain ⟨l,m,a,g⟩ := D.realize (C.base S) V E
  refine ⟨_,E,fun x => k (l x),composite m n,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := b y
    obtain ⟨x,rfl⟩ := a z
    exact ⟨x,rfl⟩
  intro x
  exact (congrArg k (g x)).trans (w x)

theorem readyOfOnto {Y : Type} {s : Y → Y → Prop} {j : X → Y} {d : X}
    (h : Initial r s j) (onto : ∀ y, ∃ x, j x = y) (old : Syntax.Ready r d) :
    Syntax.Ready s (j d) := by
  refine ⟨regularOfOnto h onto old.1,?_⟩
  intro y m
  obtain ⟨x,rfl⟩ := h.down d y m
  exact dcOfOnto h onto (old.2 x ((h.edge _ _).mpr m))

#print axioms realizationOfReduction
end LTF.CHOICE.Lift
