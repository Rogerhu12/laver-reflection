import LTF.CHOICE.LiftRise

/-! The successor extension is isomorphic over the prefix to an
extension by the presentation used by the jump formula. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {d k l pool n m i e : X}
variable {ν : X}

namespace Rise
variable (h : Rise P S ν d k l pool) (D : Final π d k l pool i) (e : Stored π cut)
  (C : P.Context H) (J : L.Context G) (proj : H = π.project G)
include h D e C proj

theorem model {j : C.Universe → J.Universe} (initial : Initial C.mem J.mem j)
    (check : ∀ x, j (C.check S x) = J.check S x) :
    ∃ (Q : Poset C.mem) (_ : Presents C.mem (C.eval d) (C.eval k) (C.eval l) Q)
      (U : Q.Cond → Prop) (E : Q.Context U) (f : E.Universe → J.Universe),
      Initial E.mem J.mem f ∧ (∀ y, ∃ x, f x = y) ∧ ∀ x, f (E.check (C.base S) x) = j x := by
  obtain ⟨Q,p⟩ := (C.base S).toSets.poset (C.eval d) (C.eval k) (C.eval l)
  refine ⟨Q,p,realizationOfReduction e C S J proj initial check Q ?_⟩
  exact fun R => D.reduce R p (fun {_} V => (h.ready V).1.1) (h.room C)

theorem next : Syntax.Ready J.mem (J.check S ν) := by
  subst H
  obtain ⟨j,a⟩ := over e C S J
  obtain ⟨Q,p,U,E,f,m,onto,k⟩ := h.model D e C J rfl a.initial a.check
  have eq := (k _).trans (a.check ν)
  rw [← eq]
  exact readyOfOnto m onto (h.jump C p E)

end Rise
#print axioms Rise.model
#print axioms Rise.next
end LTF.CHOICE.Lift
