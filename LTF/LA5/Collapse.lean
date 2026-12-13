import LTF.LA5.Edge

namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {M : Type} [Ops M]

private def link (ρ : Fin 8 → M) (x y : M) : Prop :=
  sat (ext x (ext y ρ)) Signs.interior

private def baseEnv (k : Nat) (σ : Fin (8+k) → M) (i : Fin 8) := σ (param k i)

private theorem linkAt (k : Nat) (σ : Fin (8+k) → M) (i j : Fin (8+k)) :
    sat σ (Raw.two k Signs.interior i j) ↔ link (baseEnv k σ) (σ i) (σ j) := by
  rw [Raw.two, sat_sub, link]
  apply Iff.of_eq
  apply congrArg (fun v => sat v Signs.interior)
  funext l
  refine Fin.cases ?_ (fun t => ?_) l
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) t <;> rfl

private def twoNames (ρ : Fin 8 → M) (x y z : M) : Prop :=
  ∀ u, link ρ u z ↔ (u ≠ x → u = y)

private theorem doubleAt (k : Nat) (σ : Fin (8+k) → M) (i j l : Fin (8+k)) :
    sat σ (Raw.double Signs.interior k i j l) ↔
      twoNames (baseEnv k σ) (σ i) (σ j) (σ l) := by
  simp only [Raw.double, sat, sat_iff, linkAt (k+1)]
  <;> rfl

variable [IsPA M]

/-- A nonempty row contains an element without any predecessor. -/
theorem well (ρ : Fin 8 → M) (x : M) : sat (ext x ρ) (Raw.well Signs.interior) := by
  simp only [Raw.well, sat, sat_ex, sat_and, linkAt 2, linkAt 3, linkAt 4]
  change ¬ ∃ z, link ρ x z ∧ ∀ u, link ρ u z → ∃ v, link ρ v z ∧ link ρ v u
  rintro ⟨z,hx,step⟩
  obtain ⟨v,_,hv⟩ := step rootName (rooted ρ x z hx)
  exact emptyRoot ρ v hv

omit [IsPA M] in
private theorem leftMember {ρ : Fin 8 → M} {x y z : M} (h : twoNames ρ x y z) :
    link ρ x z := (h x).mpr (fun hne => (hne rfl).elim)

/-- Both members of a Kuratowski pair are nonempty rows. Neither can
be the mandatory empty member of the outer row. -/
theorem noSim (ρ : Fin 8 → M) (x y : M) :
    ¬ sat (ext x (ext y ρ)) (Raw.sim Signs.interior) := by
  intro h
  rw [Raw.sim,sat_ex] at h
  obtain ⟨r,hr⟩ := h
  have pairs := ((sat_and ..).mp hr).2
  simp only [Raw.reads, sat_ex, sat_and, doubleAt (3+3)] at pairs
  obtain ⟨w,_,a,b,ha,hb,hw⟩ := pairs
  change twoNames ρ x x a at ha
  change twoNames ρ x y b at hb
  change twoNames ρ a b w at hw
  have ne : (rootName : M) ≠ a := by
    intro eq
    rw [← eq] at ha
    exact emptyRoot ρ x (leftMember ha)
  have eq := (hw rootName).mp (rooted ρ a w (leftMember hw)) ne
  rw [← eq] at hb
  exact emptyRoot ρ x (leftMember hb)

end LTF.LA5
