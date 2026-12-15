import LTF.CHOICE.LiftAdmit

/-! One lift, with all choices of names and support bounds constructed
over the ground model. A lower square is only used to prove density
of the base comparisons. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P L : Poset r} {D : Network P} {tail : X}
  {σ : Projection P.order L.order} {j : P.Cond → L.Cond}

namespace Ladder
variable (F : Ladder D tail σ j) {q t : L.Cond} {i : Sites r tail}

variable {S : Base r} {A : Parameters X}
  {direct : X → Prop} {g : ∀ i, F.Coordinate S A i}

theorem advance (d : F.Admission g direct) (rules : F.Rules)
    (mono : ∀ p z, P.order.le z p → L.order.le (j z) (j p))
    {p : P.Cond} (base : Prepared σ j p) :
    ∃ q : L.Cond, σ.down q = p ∧ Aligned σ j q := by
  obtain ⟨q,h,⟨B⟩⟩ := F.acceptGraph d p
  subst p
  exact ⟨q,rfl,F.aligned rules mono B (d.apart _) base g⟩

theorem lift {Y : Type} {R : Order Y} {π : Projection R P.order} {f : Y → P.Cond}
    (d : F.Admission g direct) (rules : F.Rules)
    (sq : Square π σ f j) {p : P.Cond} (h : Aligned π f p) :
    ∃ q : L.Cond, σ.down q = p ∧ Aligned σ j q :=
  F.advance d rules (fun _ _ e => sq.mono e) (fun _ _ l m => sq.projectDense h l m)

theorem realized {Y : Type} {R : Order Y} {π : Projection R P.order} {f : Y → P.Cond}
    (d : F.Admission g direct) (rules : F.Rules)
    (sq : Square π σ f j) {p : P.Cond} (h : Aligned π f p) :
    ∃ q : L.Cond, σ.down q = p ∧ ∀ G : L.Cond → Prop, L.Ground G → G q →
      P.Ground (σ.project G) ∧ ∀ x, σ.project G x → G (j x) := by
  obtain ⟨q,k,b⟩ := F.lift d rules sq h
  exact ⟨q,k,fun _ h' g' => groundLift h' S.sep F.store b g'⟩

end Ladder
#print axioms Ladder.lift
#print axioms Ladder.realized
end LTF.CHOICE.Lift
