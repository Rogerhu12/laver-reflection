import LTF.I.SignWorld

namespace LTF.I.EndUse
open A.Model Endpoint
open LaverReflection (slot)

variable {M : Type} [Ops M] [IsPA M]

def env (ρ : Fin 11 → M) (p : M) : Fin 11 → M :=
  Fin.cases p (fun i => val ρ (initial i.succ))

omit [IsPA M] in
theorem original (ρ : Fin 11 → M) :
    (fun i => val ρ (initial i)) = env ρ (ρ 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem emptyBind (η : Fin 13 → M) (x : LaverReflection.T)
    (d : LaverReflection.T) (v : LaverReflection.T)
    (hx : val η (x 13) = num 0) (hd : val η (d 13) = num 0)
    (liftD : ∀ j l, val (ext l (ext j η)) (d 15) = num 0) :
    sat η (Signs.binds x d v 13) := by
  unfold Signs.binds LaverReflection.both
  apply (sat_and ..).mpr
  constructor
  · apply (sat_suffix η (x 13) (d 13) (.num 0)).mpr
    rw [hx,hd]
    exact drops_start _
  · intro j l h
    have e : val (ext l (ext j η)) (d 15) = add j (S l) := h
    have bad := (liftD j l).symm.trans e
    have pos := lt_of_add_pos j l
    rw [← bad] at pos
    exact (not_lt_zero _ pos).elim

theorem vacuous (ρ : Fin 11 → M) (u v : M) :
    sat (ext v (ext u (env ρ (ρ 0)))) binds :=
  emptyBind (ext v (ext u (env ρ (ρ 0)))) (slot 6) (slot 9) (slot 12) rfl rfl (fun _ _ => rfl)

#check vacuous
#print axioms vacuous

end LTF.I.EndUse
