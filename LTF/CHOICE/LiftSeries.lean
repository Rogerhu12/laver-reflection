import LTF.CHOICE.LiftSeriesDef

/-! Successive lifts along a coded critical sequence. The endpoint
may be nonstandard in the arithmetic model. Existence is proved by
induction before selecting a generic through a terminal witness. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.A.Model LTF.RULES LTF.DESCENT
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}

namespace Series
variable (U : Series w)

structure Step (ground : Base w.mem) (i : M) where
  network : Network (U.pos (S i))
  tail : X
  diagram : Ladder network tail (U.link (S i)) (U.image (S i))
  square : Square (U.link i) (U.link (S i)) (U.image i) (U.image (S i))
  rules : diagram.Rules
  parameters : Parameters X
  direct : X → Prop
  coords : ∀ t, diagram.Coordinate ground parameters t
  admission : diagram.Admission coords direct

variable {ground : Base w.mem}

theorem next {i : M} (step : U.Step ground i) (h : U.Master i) : U.Master (S i) := by
  obtain ⟨p,k⟩ := h
  obtain ⟨q,_,a⟩ := step.diagram.lift step.admission step.rules step.square k
  exact ⟨q,a⟩

theorem reach (c : U.Coding) (m : M) (zero : U.Master (num 0))
    (steps : ∀ i, lt i m → Nonempty (U.Step ground i)) : U.Master m := by
  let T := fun i => le i m → U.Master i
  have d : Definable T := dp_imp (dp_or (dp_lt (dt_var 0) (dt_const m))
    (dp_eq (dt_var 0) (dt_const m))) (masterDef c)
  have a (i : M) (ih : T i) : T (S i) := by
    intro k
    have l := lt_of_lt_of_le (lt_succ_self i) k
    obtain ⟨s⟩ := steps i l
    exact U.next s (ih (le_of_lt l))
  exact induction_on m d (fun _ => zero) a (le_refl _)

theorem through (c : U.Coding) (m : M) (zero : U.Master (num 0))
    (steps : ∀ i, lt i m → Nonempty (U.Step ground i)) :
    ∃ q G, Aligned (U.link m) (U.image m) q ∧ (U.pos (S m)).Ground G ∧ G q ∧
      Definable (fun i => G (GroundCode.clip w (U.pos (S m)) q i)) ∧
      (U.pos m).Ground ((U.link m).project G) ∧
      ∀ x, (U.link m).project G x → G (U.image m x) := by
  obtain ⟨q,h⟩ := U.reach c m zero steps
  obtain ⟨G,g,k,d⟩ := GroundCode.through w (U.pos (S m)) q
  exact ⟨q,G,h,g,k,d,groundLift g ground.sep (U.down m) h k⟩

end Series
#print axioms Series.reach
#print axioms Series.through
end LTF.CHOICE.Lift
